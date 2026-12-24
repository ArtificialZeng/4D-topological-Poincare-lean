import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04E1_ThinFramingCleanCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04E2 — general-position family of discs and dual-sphere push-offs

Tubing a Whitney disc into push-offs of the dual spheres `G'_i` (library
`disc_tube_along_guiding_arc_4d`) needs ONE push-off per intersection point of the Whitney disc with
the `F'` cores. Several push-offs of the same immersed sphere meet near its double points, so the
final disc has double points between the push-offs. They are finite only if the push-offs are chosen
in general position with respect to each other, the `F'` discs and the Whitney disc.

The library engine `exists_good_parallel_sphere_pushoff` makes one such push-off at a time. Its
hypotheses (transversality and six no-triple-point conditions) and its outputs (sign-preserving
bijections and ten no-triple-point conditions) have different shapes. This module packages them as
ONE invariant that the engine preserves, so push-offs can be added one after the other:

- `SwarmW04EGenFamily orient Dd Gs act`: for a family of discs `Dd : α → (Σ b, CInfFramedDisc b)` and
  the ACTIVE spheres of `Gs : β → CInfFramedSphere M K`: bijective chart derivatives, sphere
  framings disjoint from the disc boundaries, transversality of every disc–sphere and sphere–sphere
  intersection, and no triple points among all sheets;
- **`SwarmW04EGenFamily.step`**: for an active sphere `i₀` and an inactive slot `j₀`, there is a
  push-off `g` of `Gs i₀` (thickening inside that of `Gs i₀`, core avoiding a prescribed closed set)
  such that the family with `g` in slot `j₀` again satisfies the invariant. It also records the
  bijections `D ∩ Gs i₀ ≃ D ∩ g`, `Gs i₀ ∩ Gs b ≃ g ∩ Gs b`, `self(Gs i₀) ≃ self(g)`,
  `self(Gs i₀) ≃ g ∩ Gs i₀` (all intersection sets of the push-off are in bijection with finite sets
  of the original family).
- `swarmW04EThinSphere G s`: the sphere with normal framing scaled by `s` (same core, bijective
  derivative kept). `swarmW04E_exists_thinSphere_avoid`: some thinning misses a compact set that the
  core misses. Used so that the dual spheres' framings miss the Whitney boundary (an engine
  hypothesis).

All results are unconditional (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Defs

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M}

/-- Bijective chart derivative of a disc's extension at every handle point. -/
def SwarmW04EDiscBij {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) : Prop :=
  ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))

/-- Bijective chart derivative of a sphere's local framed maps. -/
def SwarmW04ESphereBij (g : CInfFramedSphere M K) : Prop :=
  ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 (g.framing (x, v)) ∘ sphereLocalFramedMap4D g x)
      (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))

variable (M K) in
/-- A smooth framed disc together with its framed boundary. -/
abbrev SwarmW04EDiscPack : Type := Σ b : FramedDiskBoundary M K, CInfFramedDisc b

/-- Sheets of a family of discs (indexed by `α`) and spheres (indexed by `β`). -/
abbrev SwarmW04ESheet (α β : Type) : Type := (α × ClosedD2) ⊕ (β × SphereS2)

/-- The point of `M` of a sheet. -/
def swarmW04ESheetCore {α β : Type} (Dd : α → SwarmW04EDiscPack M K)
    (Gs : β → CInfFramedSphere M K) : SwarmW04ESheet α β → M
  | Sum.inl p => (Dd p.1).2.core p.2
  | Sum.inr q => (Gs q.1).core q.2

/-- Active sheets: all disc sheets, and sheets of active spheres. -/
def swarmW04ESheetAct {α β : Type} (act : β → Prop) : SwarmW04ESheet α β → Prop
  | Sum.inl _ => True
  | Sum.inr q => act q.1

/-- Sphere sheets. -/
def swarmW04EIsSph {α β : Type} : SwarmW04ESheet α β → Prop
  | Sum.inl _ => False
  | Sum.inr _ => True

/-- **General-position invariant** of a family of discs and active spheres. The no-triple-point
condition is required only for triples containing at least one sphere sheet (the engine never
needs disc-only triples). -/
structure SwarmW04EGenFamily (orient : SmoothOrientation4D M) {α β : Type}
    (Dd : α → SwarmW04EDiscPack M K) (Gs : β → CInfFramedSphere M K) (act : β → Prop) : Prop where
  dbij : ∀ a, SwarmW04EDiscBij (Dd a).2
  sbij : ∀ b, act b → SwarmW04ESphereBij (Gs b)
  disj : ∀ a b, act b → Disjoint (Set.range (Gs b).framing) (Set.range (Dd a).1.map)
  trDS : ∀ a b (x : ClosedD2) (y : SphereS2), act b → (Dd a).2.core x = (Gs b).core y →
    manifoldTransverseSign4D orient (discCoreMap4D (Dd a).2) (sphereLocalCoreMap4D (Gs b) y)
      x.1 (sphereLocalCoord4D y) ≠ 0
  trSS : ∀ b₁ b₂ (y₁ y₂ : SphereS2), act b₁ → act b₂ → (b₁, y₁) ≠ (b₂, y₂) →
    (Gs b₁).core y₁ = (Gs b₂).core y₂ →
    manifoldTransverseSign4D orient (sphereLocalCoreMap4D (Gs b₁) y₁)
      (sphereLocalCoreMap4D (Gs b₂) y₂) (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0
  nt : ∀ s₁ s₂ s₃ : SwarmW04ESheet α β, swarmW04ESheetAct act s₁ → swarmW04ESheetAct act s₂ →
    swarmW04ESheetAct act s₃ →
    (swarmW04EIsSph s₁ ∨ swarmW04EIsSph s₂ ∨ swarmW04EIsSph s₃) → s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
    swarmW04ESheetCore Dd Gs s₁ = swarmW04ESheetCore Dd Gs s₂ →
    swarmW04ESheetCore Dd Gs s₁ ≠ swarmW04ESheetCore Dd Gs s₃

lemma swarmW04E_sphereLocalCoreMap4D_coord (g : CInfFramedSphere M K) (y : SphereS2) :
    sphereLocalCoreMap4D g y (sphereLocalCoord4D y) = g.core y := by
  unfold sphereLocalCoreMap4D
  rw [sphereLocalParam4D_sphereLocalCoord4D]
  exact g.extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩

end Defs

section Step

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {orient : SmoothOrientation4D M} {α β : Type}
  {Dd : α → SwarmW04EDiscPack M K} {Gs : β → CInfFramedSphere M K} {act : β → Prop}

/-- **One push-off step.** The engine `exists_good_parallel_sphere_pushoff`, fed with the invariant,
returns a push-off `g` of the active sphere `Gs i₀`; put in the free slot `j₀`, the family again
satisfies the invariant. -/
theorem SwarmW04EGenFamily.step [Fintype α] [DecidableEq β]
    (hF : SwarmW04EGenFamily orient Dd Gs act) (hfin : {b | act b}.Finite)
    {i₀ j₀ : β} (hi₀ : act i₀) (hj₀ : ¬ act j₀)
    {E : Set M} (hE : IsClosed E) (hEdisj : Disjoint (Set.range (Gs i₀).core) E) :
    ∃ g : CInfFramedSphere M K,
      Set.range g.framing ⊆ Set.range (Gs i₀).framing ∧
      Disjoint (Set.range g.core) E ∧
      SwarmW04EGenFamily orient Dd (Function.update Gs j₀ g) (fun b => act b ∨ b = j₀) ∧
      (∀ a, Nonempty ({p : ClosedD2 × SphereS2 | (Dd a).2.core p.1 = (Gs i₀).core p.2} ≃
          {p : ClosedD2 × SphereS2 | (Dd a).2.core p.1 = g.core p.2})) ∧
      (∀ b, act b → b ≠ i₀ →
        Nonempty ({p : SphereS2 × SphereS2 | (Gs i₀).core p.1 = (Gs b).core p.2} ≃
          {p : SphereS2 × SphereS2 | g.core p.1 = (Gs b).core p.2})) ∧
      Nonempty ({p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (Gs i₀).core p.1 = (Gs i₀).core p.2} ≃
          {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g.core p.1 = g.core p.2}) ∧
      Nonempty ({p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (Gs i₀).core p.1 = (Gs i₀).core p.2} ≃
          {p : SphereS2 × SphereS2 | g.core p.1 = (Gs i₀).core p.2}) := by
  classical
  let eD : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  set T : Finset β := hfin.toFinset.erase i₀ with hT_def
  let eG : Fin T.card ≃ T := T.equivFin.symm
  have hT : ∀ c : Fin T.card, act (eG c).1 ∧ (eG c).1 ≠ i₀ := fun c => by
    have h : (eG c).1 ∈ hfin.toFinset.erase i₀ := (eG c).2
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at h
    exact ⟨h.2, h.1⟩
  have hTmem : ∀ b, act b → b ≠ i₀ → b ∈ T := fun b hb hne => by
    change b ∈ hfin.toFinset.erase i₀
    rw [Finset.mem_erase, Set.Finite.mem_toFinset]; exact ⟨hne, hb⟩
  have hGne : ∀ (c : Fin T.card) (y y' : SphereS2),
      (Sum.inr ((eG c).1, y) : SwarmW04ESheet α β) ≠ Sum.inr (i₀, y') := fun c y y' h => by
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact (hT c).2 h.1
  have hGne' : ∀ (c₁ c₂ : Fin T.card) (y₁ y₂ : SphereS2), (c₁ ≠ c₂ ∨ y₁ ≠ y₂) →
      (Sum.inr ((eG c₁).1, y₁) : SwarmW04ESheet α β) ≠ Sum.inr ((eG c₂).1, y₂) := by
    intro c₁ c₂ y₁ y₂ hor h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rcases hor with hc | hy
    · exact hc (eG.injective (Subtype.ext h.1))
    · exact hy h.2
  obtain ⟨g, hg_rng, hg_bij, hg_E, hg_eD, hg_eG, hg_eself, hg_epar,
      n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ :=
    exists_good_parallel_sphere_pushoff orient (Gs i₀) (hF.sbij i₀ hi₀)
      (fun y₁ y₂ h12 heq => hF.trSS i₀ i₀ y₁ y₂ hi₀ hi₀ (by simp [h12]) heq)
      (b_D := fun a => (Dd (eD a)).1) (fun a => (Dd (eD a)).2) (fun a => hF.dbij (eD a))
      (fun a => hF.disj (eD a) i₀ hi₀) (fun a x y heq => hF.trDS (eD a) i₀ x y hi₀ heq)
      (fun c => Gs (eG c).1)
      (fun c y₁ y₂ heq => hF.trSS i₀ (eG c).1 y₁ y₂ hi₀ (hT c).1
        (fun h => (hT c).2 (congrArg Prod.fst h).symm) heq)
      (fun y₁ y₂ y₃ h12 h13 h23 heq =>
        hF.nt (Sum.inr (i₀, y₁)) (Sum.inr (i₀, y₂)) (Sum.inr (i₀, y₃)) hi₀ hi₀ hi₀ (Or.inl trivial)
          (by simp [h12]) (by simp [h13]) (by simp [h23]) heq)
      (fun a y₁ y₂ x h12 heq =>
        hF.nt (Sum.inr (i₀, y₁)) (Sum.inr (i₀, y₂)) (Sum.inl (eD a, x)) hi₀ hi₀ trivial
          (Or.inl trivial) (by simp [h12]) (by simp) (by simp) heq)
      (fun c y₁ y₂ y₃ h12 heq =>
        hF.nt (Sum.inr (i₀, y₁)) (Sum.inr (i₀, y₂)) (Sum.inr ((eG c).1, y₃)) hi₀ hi₀ (hT c).1
          (Or.inl trivial) (by simp [h12]) (fun h => hGne c y₃ y₁ h.symm) (fun h => hGne c y₃ y₂ h.symm) heq)
      (fun a₁ a₂ x₁ x₂ y hor heq h =>
        hF.nt (Sum.inl (eD a₁, x₁)) (Sum.inl (eD a₂, x₂)) (Sum.inr (i₀, y)) trivial trivial hi₀
          (Or.inr (Or.inr trivial)) (by
            intro hs
            simp only [Sum.inl.injEq, Prod.mk.injEq] at hs
            rcases hor with ha | hx
            · exact ha (eD.injective hs.1)
            · exact hx hs.2)
          (by simp) (by simp) heq h.symm)
      (fun a c x y y' heq h =>
        hF.nt (Sum.inl (eD a, x)) (Sum.inr ((eG c).1, y')) (Sum.inr (i₀, y)) trivial (hT c).1 hi₀
          (Or.inr (Or.inr trivial)) (by simp) (by simp) (hGne c y' y) heq h.symm)
      (fun c₁ c₂ y₁ y₂ y hor heq h =>
        hF.nt (Sum.inr ((eG c₁).1, y₁)) (Sum.inr ((eG c₂).1, y₂)) (Sum.inr (i₀, y))
          (hT c₁).1 (hT c₂).1 hi₀ (Or.inl trivial) (hGne' c₁ c₂ y₁ y₂ hor) (hGne c₁ y₁ y) (hGne c₂ y₂ y) heq h.symm)
      hE hEdisj
  -- transport the engine's outputs from `Fin` indices back to `α` / `β`
  have eD_out : ∀ a : α, ∃ e : {p : ClosedD2 × SphereS2 | (Dd a).2.core p.1 = (Gs i₀).core p.2} ≃
      {p : ClosedD2 × SphereS2 | (Dd a).2.core p.1 = g.core p.2},
      ∀ p, manifoldTransverseSign4D orient (discCoreMap4D (Dd a).2)
          (sphereLocalCoreMap4D g (e p).1.2) (e p).1.1.1 (sphereLocalCoord4D (e p).1.2) =
        manifoldTransverseSign4D orient (discCoreMap4D (Dd a).2)
          (sphereLocalCoreMap4D (Gs i₀) p.1.2) p.1.1.1 (sphereLocalCoord4D p.1.2) := fun a => by
    have h := hg_eD (eD.symm a)
    have heq : eD (eD.symm a) = a := by simp
    generalize eD (eD.symm a) = a' at h heq
    subst heq; exact h
  have eG_out : ∀ b, act b → b ≠ i₀ →
      ∃ e : {p : SphereS2 × SphereS2 | (Gs i₀).core p.1 = (Gs b).core p.2} ≃
        {p : SphereS2 × SphereS2 | g.core p.1 = (Gs b).core p.2},
      ∀ p, manifoldTransverseSign4D orient (sphereLocalCoreMap4D g (e p).1.1)
          (sphereLocalCoreMap4D (Gs b) (e p).1.2) (sphereLocalCoord4D (e p).1.1)
          (sphereLocalCoord4D (e p).1.2) =
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D (Gs i₀) p.1.1)
          (sphereLocalCoreMap4D (Gs b) p.1.2) (sphereLocalCoord4D p.1.1)
          (sphereLocalCoord4D p.1.2) := fun b hb hne => by
    have h := hg_eG (eG.symm ⟨b, hTmem b hb hne⟩)
    have heq : (eG (eG.symm ⟨b, hTmem b hb hne⟩)).1 = b := by simp
    generalize (eG (eG.symm ⟨b, hTmem b hb hne⟩)).1 = b' at h heq
    subst heq; exact h
  -- no-triple facts with `g` in the old indices
  have hb_idx : ∀ b, act b → b ≠ i₀ → ∃ c : Fin T.card, (eG c).1 = b := fun b hb hne => by
    obtain ⟨c, hc⟩ := eG.surjective ⟨b, hTmem b hb hne⟩
    exact ⟨c, by rw [hc]⟩
  have NT_dd : ∀ (a₁ a₂ : α) (x₁ x₂ : ClosedD2) (y : SphereS2), (a₁, x₁) ≠ (a₂, x₂) →
      (Dd a₁).2.core x₁ = (Dd a₂).2.core x₂ → g.core y ≠ (Dd a₁).2.core x₁ := by
    intro a₁ a₂ x₁ x₂ y hne heq
    obtain ⟨c₁, rfl⟩ := eD.surjective a₁
    obtain ⟨c₂, rfl⟩ := eD.surjective a₂
    refine n8 c₁ c₂ x₁ x₂ y ?_ heq
    by_cases hc : c₁ = c₂
    · subst hc; right; intro hx; exact hne (by rw [hx])
    · left; exact hc
  have NT_dG : ∀ (a : α) (x : ClosedD2) (y y' : SphereS2),
      g.core y = (Gs i₀).core y' → g.core y ≠ (Dd a).2.core x := by
    intro a x y y' heq
    obtain ⟨c, rfl⟩ := eD.surjective a
    exact n5 c y y' x heq
  have NT_db : ∀ (a : α) (b : β) (x : ClosedD2) (y y' : SphereS2), act b → b ≠ i₀ →
      (Dd a).2.core x = (Gs b).core y' → g.core y ≠ (Dd a).2.core x := by
    intro a b x y y' hb hne heq
    obtain ⟨c, rfl⟩ := eD.surjective a
    obtain ⟨cb, rfl⟩ := hb_idx b hb hne
    exact n9 c cb x y y' heq
  have NT_GG : ∀ (y y₁ y₂ : SphereS2), y₁ ≠ y₂ → (Gs i₀).core y₁ = (Gs i₀).core y₂ →
      g.core y ≠ (Gs i₀).core y₁ := fun y y₁ y₂ h12 heq => n3 y y₁ y₂ h12 heq
  have NT_Gb : ∀ (b : β) (y y' y'' : SphereS2), act b → b ≠ i₀ →
      g.core y = (Gs i₀).core y' → g.core y ≠ (Gs b).core y'' := by
    intro b y y' y'' hb hne heq
    obtain ⟨cb, rfl⟩ := hb_idx b hb hne
    exact n7 cb y y' y'' heq
  have NT_bb : ∀ (b₁ b₂ : β) (y₁ y₂ y : SphereS2), act b₁ → act b₂ → b₁ ≠ i₀ → b₂ ≠ i₀ →
      (b₁, y₁) ≠ (b₂, y₂) → (Gs b₁).core y₁ = (Gs b₂).core y₂ → g.core y ≠ (Gs b₁).core y₁ := by
    intro b₁ b₂ y₁ y₂ y hb₁ hb₂ hn₁ hn₂ hne heq
    obtain ⟨c₁, rfl⟩ := hb_idx b₁ hb₁ hn₁
    obtain ⟨c₂, rfl⟩ := hb_idx b₂ hb₂ hn₂
    refine n10 c₁ c₂ y₁ y₂ y ?_ heq
    by_cases hc : c₁ = c₂
    · subst hc; right; intro hy; exact hne (by rw [hy])
    · left; exact hc
  have NT_ggd : ∀ (a : α) (y₁ y₂ : SphereS2) (x : ClosedD2), y₁ ≠ y₂ → g.core y₁ = g.core y₂ →
      g.core y₁ ≠ (Dd a).2.core x := by
    intro a y₁ y₂ x h12 heq
    obtain ⟨c, rfl⟩ := eD.surjective a
    exact n4 c y₁ y₂ x h12 heq
  have NT_ggb : ∀ (b : β) (y₁ y₂ y₃ : SphereS2), act b → b ≠ i₀ → y₁ ≠ y₂ →
      g.core y₁ = g.core y₂ → g.core y₁ ≠ (Gs b).core y₃ := by
    intro b y₁ y₂ y₃ hb hne h12 heq
    obtain ⟨cb, rfl⟩ := hb_idx b hb hne
    exact n6 cb y₁ y₂ y₃ h12 heq
  -- the new family
  have hne_j : ∀ b, act b → b ≠ j₀ := fun b hb h => hj₀ (h ▸ hb)
  have hGs'_old : ∀ b, act b → Function.update Gs j₀ g b = Gs b := fun b hb =>
    Function.update_of_ne (hne_j b hb) _ _
  have hGs'_new : Function.update Gs j₀ g j₀ = g := Function.update_self _ _ _
  -- sheet classification
  have hclass : ∀ s : SwarmW04ESheet α β, swarmW04ESheetAct (fun b => act b ∨ b = j₀) s →
      swarmW04ESheetAct act s ∨ ∃ y, s = Sum.inr (j₀, y) := by
    rintro (p | ⟨b, y⟩) hs
    · exact Or.inl trivial
    · rcases hs with hb | rfl
      · exact Or.inl hb
      · exact Or.inr ⟨y, rfl⟩
  have hcore_old : ∀ s : SwarmW04ESheet α β, swarmW04ESheetAct act s →
      swarmW04ESheetCore Dd (Function.update Gs j₀ g) s = swarmW04ESheetCore Dd Gs s := by
    rintro (p | ⟨b, y⟩) hs
    · rfl
    · change (Function.update Gs j₀ g b).core y = (Gs b).core y
      rw [hGs'_old b hs]
  have hcore_new : ∀ y, swarmW04ESheetCore Dd (Function.update Gs j₀ g) (Sum.inr (j₀, y)) = g.core y := fun y => by
    change (Function.update Gs j₀ g j₀).core y = g.core y
    rw [hGs'_new]
  -- NT1: no point on a `g` sheet and two distinct old sheets
  have NT1 : ∀ (y : SphereS2) (X Y : SwarmW04ESheet α β), swarmW04ESheetAct act X →
      swarmW04ESheetAct act Y → X ≠ Y → g.core y = swarmW04ESheetCore Dd Gs X →
      g.core y ≠ swarmW04ESheetCore Dd Gs Y := by
    rintro y (⟨a₁, x₁⟩ | ⟨b₁, y₁⟩) (⟨a₂, x₂⟩ | ⟨b₂, y₂⟩) hX hY hXY h1 h2
    · -- disc, disc
      have hne : (a₁, x₁) ≠ (a₂, x₂) := fun h => hXY (by rw [h])
      exact NT_dd a₁ a₂ x₁ x₂ y hne (h1.symm.trans h2) h1
    · -- disc, sphere
      change g.core y = (Dd a₁).2.core x₁ at h1
      change g.core y = (Gs b₂).core y₂ at h2
      by_cases hb : b₂ = i₀
      · rw [hb] at h2; exact NT_dG a₁ x₁ y y₂ h2 h1
      · exact NT_db a₁ b₂ x₁ y y₂ hY hb (h1.symm.trans h2) h1
    · -- sphere, disc
      change g.core y = (Gs b₁).core y₁ at h1
      change g.core y = (Dd a₂).2.core x₂ at h2
      by_cases hb : b₁ = i₀
      · rw [hb] at h1; exact NT_dG a₂ x₂ y y₁ h1 h2
      · exact NT_db a₂ b₁ x₂ y y₁ hX hb (h2.symm.trans h1) h2
    · -- sphere, sphere
      change g.core y = (Gs b₁).core y₁ at h1
      change g.core y = (Gs b₂).core y₂ at h2
      by_cases hb₁ : b₁ = i₀ <;> by_cases hb₂ : b₂ = i₀
      · rw [hb₁] at h1; rw [hb₂] at h2
        have hy : y₁ ≠ y₂ := fun h => hXY (by rw [hb₁, hb₂, h])
        exact NT_GG y y₁ y₂ hy (h1.symm.trans h2) h1
      · rw [hb₁] at h1; exact NT_Gb b₂ y y₁ y₂ hY hb₂ h1 h2
      · rw [hb₂] at h2; exact NT_Gb b₁ y y₂ y₁ hX hb₁ h2 h1
      · have hne : (b₁, y₁) ≠ (b₂, y₂) := fun h => hXY (by rw [h])
        exact NT_bb b₁ b₂ y₁ y₂ y hX hY hb₁ hb₂ hne (h1.symm.trans h2) h1
  -- NT2: no point on two distinct `g` sheets and an old sheet
  have NT2 : ∀ (y₁ y₂ : SphereS2) (X : SwarmW04ESheet α β), swarmW04ESheetAct act X → y₁ ≠ y₂ →
      g.core y₁ = g.core y₂ → g.core y₁ ≠ swarmW04ESheetCore Dd Gs X := by
    rintro y₁ y₂ (⟨a, x⟩ | ⟨b, y⟩) hX h12 heq
    · exact NT_ggd a y₁ y₂ x h12 heq
    · change g.core y₁ ≠ (Gs b).core y
      by_cases hb : b = i₀
      · rw [hb]; exact n2 y₁ y₂ y h12 heq
      · exact NT_ggb b y₁ y₂ y hX hb h12 heq
  refine ⟨g, hg_rng, hg_E, ⟨hF.dbij, ?_, ?_, ?_, ?_, ?_⟩, fun a => ?_, fun b hb hne => ?_,
    ?_, ?_⟩
  · -- sbij
    rintro b (hb | rfl)
    · rw [hGs'_old b hb]; exact hF.sbij b hb
    · rw [hGs'_new]; exact hg_bij
  · -- disj
    rintro a b (hb | rfl)
    · rw [hGs'_old b hb]; exact hF.disj a b hb
    · rw [hGs'_new]; exact (hF.disj a i₀ hi₀).mono_left hg_rng
  · -- trDS
    rintro a b x y (hb | rfl) heq
    · rw [hGs'_old b hb] at heq ⊢; exact hF.trDS a b x y hb heq
    · rw [hGs'_new] at heq ⊢
      obtain ⟨e, he⟩ := eD_out a
      let q : {p : ClosedD2 × SphereS2 | (Dd a).2.core p.1 = g.core p.2} := ⟨(x, y), heq⟩
      have h1 := he (e.symm q)
      rw [Equiv.apply_symm_apply] at h1
      change manifoldTransverseSign4D orient (discCoreMap4D (Dd a).2) (sphereLocalCoreMap4D g y)
        x.1 (sphereLocalCoord4D y) = _ at h1
      rw [h1]
      exact hF.trDS a i₀ _ _ hi₀ (e.symm q).2
  · -- trSS
    have hswap : ∀ (g₁ g₂ : CInfFramedSphere M K) (y₁ y₂ : SphereS2), g₁.core y₁ = g₂.core y₂ →
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D g₁ y₁) (sphereLocalCoreMap4D g₂ y₂)
          (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) =
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D g₂ y₂) (sphereLocalCoreMap4D g₁ y₁)
          (sphereLocalCoord4D y₂) (sphereLocalCoord4D y₁) := fun g₁ g₂ y₁ y₂ heq =>
      manifoldTransverseSign4D_swap orient (α := sphereLocalCoreMap4D g₂ y₂)
        (β := sphereLocalCoreMap4D g₁ y₁) (by
        rw [swarmW04E_sphereLocalCoreMap4D_coord, swarmW04E_sphereLocalCoreMap4D_coord]
        exact heq.symm)
    -- `g` against an old active sphere
    have hgb : ∀ (b : β) (y₁ y₂ : SphereS2), act b → g.core y₁ = (Gs b).core y₂ →
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D g y₁) (sphereLocalCoreMap4D (Gs b) y₂)
          (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0 := by
      intro b y₁ y₂ hb heq
      by_cases hbi : b = i₀
      · subst hbi
        obtain ⟨e, he⟩ := hg_epar
        let q : {p : SphereS2 × SphereS2 | g.core p.1 = (Gs b).core p.2} := ⟨(y₁, y₂), heq⟩
        have h1 := he (e.symm q)
        rw [Equiv.apply_symm_apply] at h1
        change manifoldTransverseSign4D orient (sphereLocalCoreMap4D g y₁)
          (sphereLocalCoreMap4D (Gs b) y₂) (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) = _ at h1
        rw [h1]
        exact hF.trSS b b _ _ hb hb (fun h => (e.symm q).2.1 (congrArg Prod.snd h))
          (e.symm q).2.2
      · obtain ⟨e, he⟩ := eG_out b hb hbi
        let q : {p : SphereS2 × SphereS2 | g.core p.1 = (Gs b).core p.2} := ⟨(y₁, y₂), heq⟩
        have h1 := he (e.symm q)
        rw [Equiv.apply_symm_apply] at h1
        change manifoldTransverseSign4D orient (sphereLocalCoreMap4D g y₁)
          (sphereLocalCoreMap4D (Gs b) y₂) (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) = _ at h1
        rw [h1]
        exact hF.trSS i₀ b _ _ hi₀ hb (fun h => hbi (congrArg Prod.fst h).symm) (e.symm q).2
    rintro b₁ b₂ y₁ y₂ (hb₁ | rfl) (hb₂ | rfl) hne heq
    · rw [hGs'_old b₁ hb₁, hGs'_old b₂ hb₂] at heq ⊢
      exact hF.trSS b₁ b₂ y₁ y₂ hb₁ hb₂ hne heq
    · rw [hGs'_old b₁ hb₁, hGs'_new] at heq ⊢
      rw [hswap _ _ _ _ heq]
      exact hgb b₁ y₂ y₁ hb₁ heq.symm
    · rw [hGs'_old b₂ hb₂, hGs'_new] at heq ⊢
      exact hgb b₂ y₁ y₂ hb₂ heq
    · rw [hGs'_new] at heq ⊢
      have hy : y₁ ≠ y₂ := fun h => hne (by rw [h])
      obtain ⟨e, he⟩ := hg_eself
      let q : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g.core p.1 = g.core p.2} := ⟨(y₁, y₂), hy, heq⟩
      have h1 := he (e.symm q)
      rw [Equiv.apply_symm_apply] at h1
      change manifoldTransverseSign4D orient (sphereLocalCoreMap4D g y₁)
        (sphereLocalCoreMap4D g y₂) (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) = _ at h1
      rw [h1]
      exact hF.trSS i₀ i₀ _ _ hi₀ hi₀ (fun h => (e.symm q).2.1 (congrArg Prod.snd h))
        (e.symm q).2.2
  · -- nt
    intro s₁ s₂ s₃ h₁ h₂ h₃ hsph h12 h13 h23 heq
    rcases hclass s₁ h₁ with o₁ | ⟨y₁, rfl⟩ <;> rcases hclass s₂ h₂ with o₂ | ⟨y₂, rfl⟩ <;>
      rcases hclass s₃ h₃ with o₃ | ⟨y₃, rfl⟩
    · rw [hcore_old s₁ o₁, hcore_old s₂ o₂] at heq
      rw [hcore_old s₁ o₁, hcore_old s₃ o₃]
      exact hF.nt s₁ s₂ s₃ o₁ o₂ o₃ hsph h12 h13 h23 heq
    · -- old, old, g
      rw [hcore_old s₁ o₁, hcore_old s₂ o₂] at heq
      rw [hcore_old s₁ o₁, hcore_new]
      intro h
      exact NT1 y₃ s₁ s₂ o₁ o₂ h12 h.symm (h.symm.trans heq)
    · -- old, g, old
      rw [hcore_old s₁ o₁, hcore_new] at heq
      rw [hcore_old s₁ o₁, hcore_old s₃ o₃]
      intro h
      exact NT1 y₂ s₁ s₃ o₁ o₃ h13 heq.symm (heq.symm.trans h)
    · -- old, g, g
      rw [hcore_old s₁ o₁, hcore_new] at heq
      rw [hcore_old s₁ o₁, hcore_new]
      intro h
      have hy : y₂ ≠ y₃ := fun hy => h23 (by rw [hy])
      exact NT2 y₂ y₃ s₁ o₁ hy (heq.symm.trans h) heq.symm
    · -- g, old, old
      rw [hcore_new, hcore_old s₂ o₂] at heq
      rw [hcore_new, hcore_old s₃ o₃]
      exact NT1 y₁ s₂ s₃ o₂ o₃ h23 heq
    · -- g, old, g
      rw [hcore_new, hcore_old s₂ o₂] at heq
      rw [hcore_new, hcore_new]
      intro h
      have hy : y₁ ≠ y₃ := fun hy => h13 (by rw [hy])
      exact NT2 y₁ y₃ s₂ o₂ hy h heq
    · -- g, g, old
      rw [hcore_new, hcore_new] at heq
      rw [hcore_new, hcore_old s₃ o₃]
      have hy : y₁ ≠ y₂ := fun hy => h12 (by rw [hy])
      exact NT2 y₁ y₂ s₃ o₃ hy heq
    · -- g, g, g
      rw [hcore_new, hcore_new] at heq
      rw [hcore_new, hcore_new]
      have hy12 : y₁ ≠ y₂ := fun hy => h12 (by rw [hy])
      have hy13 : y₁ ≠ y₃ := fun hy => h13 (by rw [hy])
      have hy23 : y₂ ≠ y₃ := fun hy => h23 (by rw [hy])
      exact n1 y₁ y₂ y₃ hy12 hy13 hy23 heq
  · obtain ⟨e, _⟩ := eD_out a; exact ⟨e⟩
  · obtain ⟨e, _⟩ := eG_out b hb hne; exact ⟨e⟩
  · obtain ⟨e, _⟩ := hg_eself; exact ⟨e⟩
  · obtain ⟨e, _⟩ := hg_epar; exact ⟨e⟩

end Step

section Iterate

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {orient : SmoothOrientation4D M} {α : Type}
  {Dd : α → SwarmW04EDiscPack M K}

/-- Activity of the first `k` push-off slots (all original spheres active). -/
def swarmW04EActUpTo {σ : Type} {n : ℕ} (k : ℕ) : σ ⊕ Fin n → Prop
  | Sum.inl _ => True
  | Sum.inr p => p.1 < k

lemma SwarmW04EGenFamily.congr_act {β : Type} {Gs : β → CInfFramedSphere M K}
    {act act' : β → Prop} (hF : SwarmW04EGenFamily orient Dd Gs act) (h : ∀ b, act b ↔ act' b) :
    SwarmW04EGenFamily orient Dd Gs act' := by
  have : act = act' := funext fun b => propext (h b)
  subst this; exact hF

/-- **Push-off family.** Starting from a general-position family whose original spheres are
`Gs (inl l)` and whose `n` push-off slots are inactive, push off the sphere `src p` into slot `p`
for every `p`, keeping the invariant. -/
theorem swarmW04E_exists_pushoffs [Fintype α] {σ : Type} [Finite σ] [DecidableEq σ] {n : ℕ}
    {Gs : σ ⊕ Fin n → CInfFramedSphere M K}
    (hF : SwarmW04EGenFamily orient Dd Gs (swarmW04EActUpTo 0)) (src : Fin n → σ) :
    ∃ Gs' : σ ⊕ Fin n → CInfFramedSphere M K,
      SwarmW04EGenFamily orient Dd Gs' (swarmW04EActUpTo n) ∧
      (∀ l, Gs' (Sum.inl l) = Gs (Sum.inl l)) ∧
      (∀ p, Set.range (Gs' (Sum.inr p)).framing ⊆ Set.range (Gs (Sum.inl (src p))).framing) ∧
      (∀ p a, Nonempty ({q : ClosedD2 × SphereS2 |
          (Dd a).2.core q.1 = (Gs (Sum.inl (src p))).core q.2} ≃
        {q : ClosedD2 × SphereS2 | (Dd a).2.core q.1 = (Gs' (Sum.inr p)).core q.2})) := by
  classical
  have hfin : ∀ k : ℕ, {b : σ ⊕ Fin n | swarmW04EActUpTo k b}.Finite := fun _ => Set.toFinite _
  have key : ∀ k : ℕ, k ≤ n → ∃ Gs' : σ ⊕ Fin n → CInfFramedSphere M K,
      SwarmW04EGenFamily orient Dd Gs' (swarmW04EActUpTo k) ∧
      (∀ l, Gs' (Sum.inl l) = Gs (Sum.inl l)) ∧
      (∀ p : Fin n, p.1 < k →
        Set.range (Gs' (Sum.inr p)).framing ⊆ Set.range (Gs (Sum.inl (src p))).framing ∧
        ∀ a, Nonempty ({q : ClosedD2 × SphereS2 |
            (Dd a).2.core q.1 = (Gs (Sum.inl (src p))).core q.2} ≃
          {q : ClosedD2 × SphereS2 | (Dd a).2.core q.1 = (Gs' (Sum.inr p)).core q.2})) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨Gs, hF, fun _ => rfl, fun p hp => absurd hp (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨Gs₁, hF₁, hl₁, hp₁⟩ := ih (Nat.le_of_succ_le hk)
      set j₀ : σ ⊕ Fin n := Sum.inr ⟨k, hk⟩ with hj₀_def
      set i₀ : σ ⊕ Fin n := Sum.inl (src ⟨k, hk⟩) with hi₀_def
      have hi₀ : swarmW04EActUpTo k i₀ := trivial
      have hj₀ : ¬ swarmW04EActUpTo k j₀ := fun h => lt_irrefl k h
      obtain ⟨g, hg_rng, -, hF₂, hg_eq, -, -, -⟩ :=
        hF₁.step (hfin k) hi₀ hj₀ isClosed_empty (Set.disjoint_empty _)
      refine ⟨Function.update Gs₁ j₀ g, hF₂.congr_act fun b => ?_, fun l => ?_, fun p hp => ?_⟩
      · rcases b with l | p
        · exact ⟨fun _ => trivial, fun _ => Or.inl trivial⟩
        · change (p.1 < k ∨ Sum.inr p = j₀) ↔ p.1 < k + 1
          constructor
          · rintro (h | h)
            · omega
            · rw [hj₀_def] at h
              have := congrArg Fin.val (Sum.inr_injective h)
              simp at this; omega
          · intro h
            rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
            · exact Or.inl h'
            · right; rw [hj₀_def]; congr 1; exact Fin.ext h'
      · rw [Function.update_of_ne (by simp [hj₀_def]), hl₁ l]
      · by_cases hpk : p.1 < k
        · have hne : (Sum.inr p : σ ⊕ Fin n) ≠ j₀ := by
            rw [hj₀_def]; intro h
            have := congrArg Fin.val (Sum.inr_injective h)
            simp at this; omega
          rw [Function.update_of_ne hne]
          exact hp₁ p hpk
        · have hpk' : p.1 = k := by omega
          have hpe : p = ⟨k, hk⟩ := Fin.ext hpk'
          subst hpe
          rw [← hj₀_def, Function.update_self]
          have hsrc : Gs₁ i₀ = Gs (Sum.inl (src ⟨k, hk⟩)) := hl₁ _
          refine ⟨hsrc ▸ hg_rng, fun a => ?_⟩
          rw [← hsrc]
          exact hg_eq a
  obtain ⟨Gs', hF', hl', hp'⟩ := key n le_rfl
  exact ⟨Gs', hF', hl', fun p => (hp' p p.2).1, fun p => (hp' p p.2).2⟩

end Iterate

section ThinSphere

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M}

lemma swarmW04E_smul_mem_closedD2 {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (w : ClosedD2) :
    s • (w : Euc 2) ∈ ClosedD2 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have := norm_le_one_of_closedD2 w
  nlinarith [norm_nonneg (w : Euc 2)]

/-- The sphere with normal framing scaled by `s ∈ (0, 1]`: `(x, w) ↦ G (x, s w)`. -/
def swarmW04EThinSphere (G : CInfFramedSphere M K) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    CInfFramedSphere M K where
  framing := ⟨fun p => G.framing (p.1, ⟨s • (p.2 : Euc 2), swarmW04E_smul_mem_closedD2 hs hs1 p.2⟩),
    G.framing.continuous.comp (continuous_fst.prodMk (Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_snd).const_smul s) _))⟩
  disjoint_K := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hK
    exact Set.disjoint_left.mp G.disjoint_K ⟨_, rfl⟩ hK
  locally_injective := fun p => by
    let T : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q =>
      (q.1, ⟨s • (q.2 : Euc 2), swarmW04E_smul_mem_closedD2 hs hs1 q.2⟩)
    have hTc : Continuous T := continuous_fst.prodMk (Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_snd).const_smul s) _)
    have hTi : Function.Injective T := fun q₁ q₂ h => by
      have h1 : q₁.1 = q₂.1 := by
        have := congrArg Prod.fst h
        exact this
      have h2 : s • (q₁.2 : Euc 2) = s • (q₂.2 : Euc 2) :=
        congrArg (fun r : SphereS2 × ClosedD2 => (r.2 : Euc 2)) h
      exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) hs.ne' h2))
    obtain ⟨U, hU, hinj⟩ := G.locally_injective (T p)
    exact ⟨T ⁻¹' U, hTc.continuousAt.preimage_mem_nhds hU, fun q₁ hq₁ q₂ hq₂ h =>
      hTi (hinj hq₁ hq₂ h)⟩
  extMap := fun p => G.extMap (p.1, s • p.2)
  contMDiff_extMap := G.contMDiff_extMap.comp
    (contDiff_fst.prodMk (contDiff_snd.const_smul s)).contMDiff
  extMap_eq := fun x v => G.extMap_eq x ⟨s • v.1, swarmW04E_smul_mem_closedD2 hs hs1 v⟩

variable (G : CInfFramedSphere M K) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)

theorem swarmW04EThinSphere_core (y : SphereS2) :
    (swarmW04EThinSphere G hs hs1).core y = G.core y := by
  change G.framing (y, ⟨s • (0 : Euc 2), _⟩) = G.framing (y, ⟨0, _⟩)
  congr 2; exact Subtype.ext (smul_zero s)

theorem swarmW04EThinSphere_localCore :
    sphereLocalCoreMap4D (swarmW04EThinSphere G hs hs1) = sphereLocalCoreMap4D G := by
  funext y u
  change G.extMap (sphereLocalParam4D y u, s • (0 : Euc 2)) = G.extMap (sphereLocalParam4D y u, 0)
  rw [smul_zero]

theorem swarmW04EThinSphere_range_subset :
    Set.range (swarmW04EThinSphere G hs hs1).framing ⊆ Set.range G.framing := by
  rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩

theorem swarmW04EThinSphere_bij (hG : SwarmW04ESphereBij G) :
    SwarmW04ESphereBij (swarmW04EThinSphere G hs hs1) := by
  intro x v
  have hfun : sphereLocalFramedMap4D (swarmW04EThinSphere G hs hs1) x =
      sphereLocalFramedMap4D G x ∘ swarmW04DScale s := by
    funext z
    change G.extMap (sphereLocalParam4D x (euc4ToEuc2Prod z).1, s • (euc4ToEuc2Prod z).2) =
      G.extMap (sphereLocalParam4D x (euc4ToEuc2Prod (swarmW04DScale s z)).1,
        (euc4ToEuc2Prod (swarmW04DScale s z)).2)
    rw [swarmW04DScale_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hpt : swarmW04DScale s (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)) =
      euc2ProdToEuc4 (sphereLocalCoord4D x, (⟨s • v.1, swarmW04E_smul_mem_closedD2 hs hs1 v⟩ :
        ClosedD2).1) := by
    rw [swarmW04DScale_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hfr : (swarmW04EThinSphere G hs hs1).framing (x, v) =
      sphereLocalFramedMap4D G x (swarmW04DScale s (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
    rw [hpt]
    change G.framing (x, ⟨s • v.1, _⟩) = G.extMap (sphereLocalParam4D x
      (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, s • v.1))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, s • v.1))).2)
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
    exact (G.extMap_eq x ⟨s • v.1, swarmW04E_smul_mem_closedD2 hs hs1 v⟩).symm
  rw [hfr, hfun]
  have hsm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D G x)
      (swarmW04DScale s (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
    have hp : ContDiff ℝ ∞ (sphereLocalParam4D x) := by
      unfold sphereLocalParam4D
      split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinusOriented
    exact (G.contMDiff_extMap.comp ((hp.comp swarmW04C_contDiff_fst).prodMk
      swarmW04C_contDiff_snd).contMDiff).contMDiffAt
  refine swarmW04D_bij_comp hsm ?_ (swarmW04DScale s).differentiableAt
    (by rw [ContinuousLinearMap.fderiv]; exact swarmW04DScale_bijective hs.ne')
  have hb := hG x ⟨s • v.1, swarmW04E_smul_mem_closedD2 hs hs1 v⟩
  rw [hpt]
  have hfr' : sphereLocalFramedMap4D G x (euc2ProdToEuc4 (sphereLocalCoord4D x, s • v.1)) =
      G.framing (x, ⟨s • v.1, swarmW04E_smul_mem_closedD2 hs hs1 v⟩) := by
    change G.extMap (sphereLocalParam4D x
      (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, s • v.1))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, s • v.1))).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
    exact G.extMap_eq x ⟨s • v.1, swarmW04E_smul_mem_closedD2 hs hs1 v⟩
  rw [hfr']
  exact hb

/-- Some thinning of `G` misses a compact set `C` that its core misses. -/
theorem swarmW04E_exists_thinSphere_avoid {C : Set M} (hC : IsCompact C)
    (hcore : Disjoint (Set.range G.core) C) :
    ∃ (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1),
      Disjoint (Set.range (swarmW04EThinSphere G hs hs1).framing) C := by
  have hS : IsCompact ((fun y : Euc 3 => (y, (0 : Euc 2))) '' SphereS2) :=
    (isCompact_sphere 0 1).image (continuous_id.prodMk continuous_const)
  have hO : IsOpen (G.extMap ⁻¹' Cᶜ) :=
    hC.isClosed.isOpen_compl.preimage G.contMDiff_extMap.continuous
  have hSO : (fun y : Euc 3 => (y, (0 : Euc 2))) '' SphereS2 ⊆ G.extMap ⁻¹' Cᶜ := by
    rintro _ ⟨y, hy, rfl⟩ hyC
    have h := G.extMap_eq ⟨y, hy⟩ ⟨0, mem_closedBall_self zero_le_one⟩
    exact Set.disjoint_left.mp hcore ⟨⟨y, hy⟩, h.symm.trans rfl⟩ (h ▸ hyC)
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_thickening_subset_open hO hSO
  set s₀ : ℝ := min (δ / 2) 1 with hs₀_def
  have hs₀ : 0 < s₀ := lt_min (by linarith) one_pos
  have hs₁ : s₀ ≤ 1 := min_le_right _ _
  refine ⟨s₀, hs₀, hs₁, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hpC
  have hmem : ((p.1 : Euc 3), s₀ • (p.2 : Euc 2)) ∈
      Metric.thickening δ ((fun y : Euc 3 => (y, (0 : Euc 2))) '' SphereS2) := by
    refine Metric.mem_thickening_iff.mpr ⟨((p.1 : Euc 3), 0), ⟨p.1, p.1.2, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs₀]
    have h2 := norm_le_one_of_closedD2 p.2
    have h3 : s₀ ≤ δ / 2 := min_le_left _ _
    refine max_lt hδ ?_
    nlinarith [norm_nonneg (p.2 : Euc 2)]
  have hval : (swarmW04EThinSphere G hs₀ hs₁).framing p =
      G.extMap ((p.1 : Euc 3), s₀ • (p.2 : Euc 2)) :=
    (G.extMap_eq p.1 ⟨s₀ • (p.2 : Euc 2), swarmW04E_smul_mem_closedD2 hs₀ hs₁ p.2⟩).symm
  exact hsub hmem (hval ▸ hpC)

end ThinSphere

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SwarmW04EGenFamily.step
#print axioms Poincare4DModern.Core.swarmW04E_exists_pushoffs
#print axioms Poincare4DModern.Core.swarmW04EThinSphere
#print axioms Poincare4DModern.Core.swarmW04EThinSphere_bij
#print axioms Poincare4DModern.Core.swarmW04E_exists_thinSphere_avoid
