import I4CObstruction
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereTopHomology

/-!
# Adjudication of the paired run (`lead_h1_i4_chain_r16_cx`) & annulus engine (`I4CAdjudicateCX`)
Proves unconditionally: `clopenProjection1_comp_of_subset`/`_disjoint`, `exists_nonzero_h1_circle`,
`clopenObstructionMap_ne_zero_of_annulus_retract`, and T2 refutations of the paired run's
`ConnectingDiskImageLeaf` and `DiskGenerationLeaf`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

universe u

section ClopenProjectionEval

/-- If `g : Y → A` lands inside clopen `C ⊆ A`, then `(C ↪ A)_* ∘ clopenProjection1 hC ∘ g_* = g_*`. -/
theorem clopenProjection1_comp_of_subset {Y A : Type u} [TopologicalSpace Y] [TopologicalSpace A]
    {C : Set A} (hC : IsClopen C) (g : C(Y, A)) (hg : ∀ y, g y ∈ C) :
    (integralSingularHomologyMap 1 (singularSubspaceInclusion C)).comp
      ((clopenProjection1 hC).comp (integralSingularHomologyMap 1 g)) =
      integralSingularHomologyMap 1 g := by
  let gC : C(Y, C) := ⟨fun y => ⟨g y, hg y⟩, g.continuous.subtype_mk _⟩
  have h1 : (clopenOptionMap hC).comp g = (sumInlMap C).comp gC := by
    apply ContinuousMap.ext; intro y
    change (if h : g y ∈ C then Sum.inl (⟨g y, h⟩ : C) else Sum.inr PUnit.unit) = Sum.inl ⟨g y, hg y⟩
    rw [dite_eq_left (hg y)]
  have h2 : (singularSubspaceInclusion C).comp gC = g := rfl
  ext z
  simp only [LinearMap.comp_apply, clopenProjection1]
  have h3 : integralSingularHomologyMap 1 (clopenOptionMap hC) (integralSingularHomologyMap 1 g z) =
      integralSingularHomologyMap 1 (sumInlMap C) (integralSingularHomologyMap 1 gC z) := by
    change ((integralSingularHomologyMap 1 (clopenOptionMap hC)).comp
      (integralSingularHomologyMap 1 g)) z =
      ((integralSingularHomologyMap 1 (sumInlMap C)).comp (integralSingularHomologyMap 1 gC)) z
    rw [← integralSingularHomologyMap_comp, ← integralSingularHomologyMap_comp, h1]
  rw [h3]
  have h4 : (sumInlEquiv1 C).toLinearMap (integralSingularHomologyMap 1 (sumInlMap C)
      (integralSingularHomologyMap 1 gC z)) = integralSingularHomologyMap 1 gC z :=
    (LinearEquiv.ofBijective _ (sumInl_homology1_bijective C)).symm_apply_apply _
  rw [h4]
  change ((integralSingularHomologyMap 1 (singularSubspaceInclusion C)).comp
    (integralSingularHomologyMap 1 gC)) z = integralSingularHomologyMap 1 g z
  rw [← integralSingularHomologyMap_comp, h2]

/-- If `g : Y → A` avoids clopen `C ⊆ A`, then `clopenProjection1 hC ∘ g_* = 0`. -/
theorem clopenProjection1_comp_of_disjoint {Y A : Type u} [TopologicalSpace Y] [TopologicalSpace A]
    {C : Set A} (hC : IsClopen C) (g : C(Y, A)) (hg : ∀ y, g y ∉ C) :
    (clopenProjection1 hC).comp (integralSingularHomologyMap 1 g) = 0 := by
  have h1 : (clopenOptionMap hC).comp g = ContinuousMap.const Y (Sum.inr PUnit.unit) := by
    apply ContinuousMap.ext; intro y
    change (if h : g y ∈ C then Sum.inl (⟨g y, h⟩ : C) else Sum.inr PUnit.unit) = Sum.inr PUnit.unit
    rw [dite_eq_right (hg y)]
  ext z
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, clopenProjection1]
  have h2 : integralSingularHomologyMap 1 (clopenOptionMap hC) (integralSingularHomologyMap 1 g z) = 0 := by
    change ((integralSingularHomologyMap 1 (clopenOptionMap hC)).comp
      (integralSingularHomologyMap 1 g)) z = 0
    rw [← integralSingularHomologyMap_comp, h1,
      integralSingularHomologyMap_const 1 (by decide) (Sum.inr PUnit.unit)]
    rfl
  rw [h2, map_zero]

/-- `H_1(S^1; ℤ)` is nontrivial (via `integralSphereTopHomologyEquiv`). -/
theorem exists_nonzero_h1_circle :
    ∃ c : integralSingularHomology 1 (sphere (0 : Disk 2) 1), c ≠ 0 := by
  let e := integralSphereTopHomologyEquiv 0 (Disk 2) (by simp [Disk])
  refine ⟨e.symm 1, ?_⟩
  intro h0
  have h1 : (1 : ℤ) = 0 := by simpa [h0] using e.apply_symm_apply 1
  norm_num at h1

/-- Annulus-retraction engine: any annulus `S^1 × I → X` joining clopen `C ⊆ A` at `t = 0`
to `A \ C` at `t = 1`, with a retraction `ret : X → S^1` inverting `s ↦ ann (s, 0)`,
yields a class `x ∈ H_2(X, A; ℤ)` with `clopenObstructionMap hC x ≠ 0`. -/
theorem clopenObstructionMap_ne_zero_of_annulus_retract
    {X : Type} [TopologicalSpace X] {A : Set X} {C : Set A} (hC : IsClopen C)
    (ann : C(sphere (0 : Disk 2) 1 × unitInterval, X))
    (h0 : ∀ s, ann (s, 0) ∈ A) (h0C : ∀ s, (⟨ann (s, 0), h0 s⟩ : A) ∈ C)
    (h1 : ∀ s, ann (s, 1) ∈ A) (h1nC : ∀ s, (⟨ann (s, 1), h1 s⟩ : A) ∉ C)
    (ret : C(X, sphere (0 : Disk 2) 1)) (hret : ∀ s, ret (ann (s, 0)) = s) :
    ∃ x : integralRelativeHomology 2 A, clopenObstructionMap hC x ≠ 0 := by
  let S1 := sphere (0 : Disk 2) 1
  let B : Set (S1 × unitInterval) := {q | q.2 = 0 ∨ q.2 = 1}
  have hmaps : MapsTo ann B A := by
    rintro ⟨s, t⟩ (ht | ht)
    · dsimp only at ht; subst ht; exact h0 s
    · dsimp only at ht; subst ht; exact h1 s
  let i0 : C(S1, B) := ⟨fun s => ⟨(s, 0), Or.inl rfl⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let i1 : C(S1, B) := ⟨fun s => ⟨(s, 1), Or.inr rfl⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  have hhom : ((singularSubspaceInclusion B).comp i0).Homotopic
      ((singularSubspaceInclusion B).comp i1) :=
    ⟨{ toFun := fun q => (q.2, q.1)
       continuous_toFun := continuous_snd.prodMk continuous_fst
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl }⟩
  obtain ⟨c, hc⟩ := exists_nonzero_h1_circle
  have hker : integralSingularHomologyMap 1 (singularSubspaceInclusion B)
      (integralSingularHomologyMap 1 i1 c - integralSingularHomologyMap 1 i0 c) = 0 := by
    rw [map_sub]
    change ((integralSingularHomologyMap 1 (singularSubspaceInclusion B)).comp
        (integralSingularHomologyMap 1 i1)) c -
      ((integralSingularHomologyMap 1 (singularSubspaceInclusion B)).comp
        (integralSingularHomologyMap 1 i0)) c = 0
    rw [← integralSingularHomologyMap_comp, ← integralSingularHomologyMap_comp,
      integralSingularHomologyMap_homotopic 1 hhom, sub_self]
  obtain ⟨g, hg⟩ := (integralRelative_exact_subspace 1 B _).mp hker
  refine ⟨integralRelativeHomologyMap 2 ann hmaps g, ?_⟩
  intro hzero
  let annB : C(B, A) := singularPairRestriction ann hmaps
  have hbd : integralRelativeConnecting 1 A (integralRelativeHomologyMap 2 ann hmaps g) =
      integralSingularHomologyMap 1 (annB.comp i1) c -
        integralSingularHomologyMap 1 (annB.comp i0) c := by
    have hnat := LinearMap.congr_fun (integralRelativeConnecting_natural 1 ann hmaps) g
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hg, map_sub] at hnat
    rw [integralSingularHomologyMap_comp, integralSingularHomologyMap_comp]
    exact hnat.symm
  have hdisj : clopenProjection1 hC (integralSingularHomologyMap 1 (annB.comp i1) c) = 0 := by
    have h := LinearMap.congr_fun (clopenProjection1_comp_of_disjoint hC (annB.comp i1) h1nC) c
    simpa using h
  have hsub : integralSingularHomologyMap 1 (singularSubspaceInclusion C)
      (clopenProjection1 hC (integralSingularHomologyMap 1 (annB.comp i0) c)) =
      integralSingularHomologyMap 1 (annB.comp i0) c := by
    have h := LinearMap.congr_fun (clopenProjection1_comp_of_subset hC (annB.comp i0) h0C) c
    simpa using h
  have hobs : clopenObstructionMap hC (integralRelativeHomologyMap 2 ann hmaps g) =
      - integralSingularHomologyMap 1 ((singularSubspaceInclusion A).comp (annB.comp i0)) c := by
    simp only [clopenObstructionMap, LinearMap.comp_apply, hbd, map_sub, hdisj, zero_sub, map_neg]
    rw [integralSingularHomologyMap_comp, LinearMap.comp_apply, hsub]
    change -(integralSingularHomologyMap 1 (singularSubspaceInclusion A)
      (integralSingularHomologyMap 1 (annB.comp i0) c)) = _
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
  have hcomp_id : ret.comp ((singularSubspaceInclusion A).comp (annB.comp i0)) = ContinuousMap.id S1 := by
    apply ContinuousMap.ext; intro s; exact hret s
  have hret0 : integralSingularHomologyMap 1 ret
      (clopenObstructionMap hC (integralRelativeHomologyMap 2 ann hmaps g)) = 0 := by
    rw [hzero, map_zero]
  rw [hobs, map_neg] at hret0
  change - ((integralSingularHomologyMap 1 ret).comp
    (integralSingularHomologyMap 1 ((singularSubspaceInclusion A).comp (annB.comp i0)))) c = 0 at hret0
  rw [← integralSingularHomologyMap_comp, hcomp_id, integralSingularHomologyMap_id] at hret0
  exact hc (neg_eq_zero.mp hret0)

end ClopenProjectionEval

section AdjudicatePairedRun

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Verbatim copy of paired run `I4XStatements.DiskTwo` and `diskTwoBoundary`
(`lead_h1_i4_chain_r16_cx/source/I4XStatements.lean:68-69`). -/
abbrev CXDiskTwo := closedBall (0 : Disk 2) 1
def cxDiskTwoBoundary : Set CXDiskTwo := {x | x.val ∈ sphere 0 1}

/-- Verbatim copy of paired run `I4XStatements.diskClasses` (`I4XStatements.lean:71-74`). -/
def cxDiskClasses (n : ℕ) (X : Set (W U)) :
    Set (integralRelativeHomology 2 (minusBoundary n X)) :=
  {z | ∃ (f : C(CXDiskTwo, X)) (hf : MapsTo f cxDiskTwoBoundary (minusBoundary n X)),
    z ∈ LinearMap.range (integralRelativeHomologyMap 2 f hf)}

/-- Verbatim copy of paired run `I4XStatements.TailInput` (`I4XStatements.lean:17-23`). -/
structure CXTailInput (R : OriginalRealization U) (d m n h : ℕ) (X : Set (W U)) : Prop where
  positive : 0 < n
  closed : IsClosed X
  invariants : InvUpTo 3 n X
  meets : ComponentsMeetFrontier U (minusSide n) X
  above : X ⊆ {x | R.inputs.level (m + d) < R.function x}
  deep : originalTail R h ⊆ X

/-- Verbatim copy of paired run `I4XStatements.DiskGenerationLeaf` (`I4XStatements.lean:76-78`). -/
def CXDiskGenerationLeaf (R : OriginalRealization U) : Prop :=
  ∀ (d m n h : ℕ) (X : Set (W U)) (_ : NeatFrontier U X), CXTailInput R d m n h X →
    Submodule.span ℤ (cxDiskClasses n X) = ⊤

/-- Verbatim copy of paired run `I4XDiskGeneration.ConnectingDiskImageLeaf` (`I4XDiskGeneration.lean:21-25`). -/
def CXConnectingDiskImageLeaf (R : OriginalRealization U) : Prop :=
  ∀ (d m n h : ℕ) (X : Set (W U)) (_ : NeatFrontier U X), CXTailInput R d m n h X →
    ∀ a, integralSingularHomologyMap 1 (singularSubspaceInclusion (minusBoundary n X)) a = 0 →
      ∃ z ∈ Submodule.span ℤ (cxDiskClasses n X),
        integralRelativeConnecting 1 (minusBoundary n X) z = a

/-- `cxDiskTwoBoundary` is connected (homeomorphic to `sphere (0 : Disk 2) 1`). -/
lemma isConnected_cxDiskTwoBoundary : IsConnected (univ : Set cxDiskTwoBoundary) := by
  let e : (sphere (0 : Disk 2) 1 : Set (Disk 2)) → cxDiskTwoBoundary :=
    fun s => ⟨⟨s.val, sphere_subset_closedBall s.property⟩, s.property⟩
  have he_cont : Continuous e :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _
  have he_surj : Surjective e := fun ⟨⟨v, _⟩, hv⟩ => ⟨⟨v, hv⟩, rfl⟩
  have hS1 : IsConnected (univ : Set (sphere (0 : Disk 2) 1)) := by
    have h := isConnected_attachArc_two .interior
    have heq : attachArc .interior 2 = sphere (0 : Disk 2) 1 := rfl
    rw [heq] at h
    obtain ⟨x, hx⟩ := h.nonempty
    exact ⟨⟨⟨x, hx⟩, mem_univ _⟩,
      (Topology.IsInducing.subtypeVal.isPreconnected_image (s := univ)).mp
        (by simpa only [image_univ, Subtype.range_coe] using h.isPreconnected)⟩
  simpa [he_surj.range_eq] using hS1.image e he_cont.continuousOn

/-- Every disk-class element `z ∈ cxDiskClasses n X` lies in the kernel of `clopenObstructionMap`. -/
theorem clopenObstructionMap_eq_zero_of_mem_cxDiskClasses {n : ℕ} {X : Set (W U)}
    {C : Set (minusBoundary n X)} (hC : IsClopen C)
    {z : integralRelativeHomology 2 (minusBoundary n X)} (hz : z ∈ cxDiskClasses n X) :
    clopenObstructionMap hC z = 0 := by
  obtain ⟨f, hf, w, rfl⟩ := hz
  let fB : C(cxDiskTwoBoundary, minusBoundary n X) := singularPairRestriction f hf
  have hconn : IsConnected (fB '' univ) :=
    isConnected_cxDiskTwoBoundary.image fB fB.continuous.continuousOn
  have hsplit : (∀ y, fB y ∈ C) ∨ (∀ y, fB y ∉ C) := by
    by_cases hex : ∃ y, fB y ∈ C
    · left
      obtain ⟨y0, hy0⟩ := hex
      intro y
      by_contra hny
      obtain ⟨u, -, huC, hunC⟩ := hconn.isPreconnected C Cᶜ
        hC.isOpen hC.isClosed.isOpen_compl
        (fun u _ => by by_cases hu : u ∈ C <;> [exact Or.inl hu; exact Or.inr hu])
        ⟨fB y0, ⟨y0, mem_univ _, rfl⟩, hy0⟩
        ⟨fB y, ⟨y, mem_univ _, rfl⟩, hny⟩
      exact hunC huC
    · right; intro y hy; exact hex ⟨y, hy⟩
  rcases hsplit with hfg | hfg
  · have hnat := LinearMap.congr_fun (integralRelativeConnecting_natural 1 f hf) w
    simp only [clopenObstructionMap, LinearMap.comp_apply]
    rw [← LinearMap.comp_apply (integralRelativeConnecting 1 (minusBoundary n X)),
      ← hnat, LinearMap.comp_apply]
    rw [integralSingularHomologyMap_comp, LinearMap.comp_apply]
    have hp := LinearMap.congr_fun (clopenProjection1_comp_of_subset hC fB hfg)
      (integralRelativeConnecting 1 cxDiskTwoBoundary w)
    simp only [LinearMap.comp_apply] at hp
    rw [hp]
    have hnat' : integralSingularHomologyMap 1 fB (integralRelativeConnecting 1 cxDiskTwoBoundary w) =
        integralRelativeConnecting 1 (minusBoundary n X) (integralRelativeHomologyMap 2 f hf w) := by
      simpa [fB] using hnat
    rw [hnat']
    exact (integralRelative_exact_subspace 1 (minusBoundary n X) _).mpr ⟨_, rfl⟩
  · have hnat := LinearMap.congr_fun (integralRelativeConnecting_natural 1 f hf) w
    simp only [clopenObstructionMap, LinearMap.comp_apply]
    rw [← LinearMap.comp_apply (integralRelativeConnecting 1 (minusBoundary n X)),
      ← hnat, LinearMap.comp_apply]
    have hp := LinearMap.congr_fun (clopenProjection1_comp_of_disjoint hC fB hfg)
      (integralRelativeConnecting 1 cxDiskTwoBoundary w)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hp
    rw [hp, map_zero]

/-- Every element in the ℤ-span of `cxDiskClasses n X` lies in the kernel of `clopenObstructionMap`. -/
theorem clopenObstructionMap_eq_zero_of_mem_span_cxDiskClasses {n : ℕ} {X : Set (W U)}
    {C : Set (minusBoundary n X)} (hC : IsClopen C)
    {z : integralRelativeHomology 2 (minusBoundary n X)}
    (hz : z ∈ Submodule.span ℤ (cxDiskClasses n X)) :
    clopenObstructionMap hC z = 0 :=
  (Submodule.span_le (p := LinearMap.ker (clopenObstructionMap hC))).mpr
    (fun _ hy => clopenObstructionMap_eq_zero_of_mem_cxDiskClasses hC hy) hz

/-- T2 COMPILED REFUTATION: any tail carrying a nonzero `clopenObstructionMap` class
refutes the paired run's `ConnectingDiskImageLeaf` (`I4XDiskGeneration.lean:21`). -/
theorem not_cxConnectingDiskImage_of_clopen_obstruction {n : ℕ} {X : Set (W U)}
    {C : Set (minusBoundary n X)} (hC : IsClopen C)
    (hobs : ∃ x : integralRelativeHomology 2 (minusBoundary n X), clopenObstructionMap hC x ≠ 0) :
    ∃ a : integralSingularHomology 1 (minusBoundary n X),
      integralSingularHomologyMap 1 (singularSubspaceInclusion (minusBoundary n X)) a = 0 ∧
      ¬ ∃ z ∈ Submodule.span ℤ (cxDiskClasses n X),
        integralRelativeConnecting 1 (minusBoundary n X) z = a := by
  obtain ⟨x, hx⟩ := hobs
  refine ⟨integralRelativeConnecting 1 (minusBoundary n X) x,
    (integralRelative_exact_subspace 1 (minusBoundary n X) _).mpr ⟨x, rfl⟩, ?_⟩
  rintro ⟨z, hz, hza⟩
  have hz0 := clopenObstructionMap_eq_zero_of_mem_span_cxDiskClasses hC hz
  simp only [clopenObstructionMap, LinearMap.comp_apply] at hz0 hx
  rw [hza] at hz0
  exact hx hz0

/-- T2 COMPILED REFUTATION: the same obstruction also refutes `DiskGenerationLeaf` (`I4XStatements.lean:76`). -/
theorem not_cxDiskGeneration_of_clopen_obstruction {n : ℕ} {X : Set (W U)}
    {C : Set (minusBoundary n X)} (hC : IsClopen C)
    (hobs : ∃ x : integralRelativeHomology 2 (minusBoundary n X), clopenObstructionMap hC x ≠ 0) :
    Submodule.span ℤ (cxDiskClasses n X) ≠ ⊤ := by
  obtain ⟨x, hx⟩ := hobs
  intro htop
  have hxmem : x ∈ Submodule.span ℤ (cxDiskClasses n X) := by rw [htop]; trivial
  exact hx (clopenObstructionMap_eq_zero_of_mem_span_cxDiskClasses hC hxmem)

end AdjudicatePairedRun

end Poincare4D.H1.Handle.I4C
