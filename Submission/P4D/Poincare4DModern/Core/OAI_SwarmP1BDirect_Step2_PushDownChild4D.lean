import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownSeam4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Stage1Clear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4B-3a: Complete Child-to-Parent Surface Clearing (`OAI_SwarmP1BDirect_Step2_PushDownChild4D`)

Defines the reusable generic-cap and good-tower-hits predicates (`P1BStep2GenericCap`,
`P1BStep2GoodSurfaceHits`, `P1BStep2GoodTowerHits`, `p1bStep2_towerAboveRoot`), proves their
diffeomorphism-invariance and finiteness lemmas, and proves `p1bStep2_clear_childSurface_to_parent`:
iterates `p1bStep2_pushOff_childFramedSurface_to_parent` to clear ALL finite simple transverse
regular-interior crossings of `C` on `child` across the attaching seam onto `parent`, returning an
explicit disjoint list `new_pairs` of opposite-sign torus pairs on `parent.sites.torusInclusion o.1.1`
while preserving `discSelfInterSignSum`, collar germ, `Z_prot`, and an open neighborhood of
`X_keep ∪ (range C.disc.core ∩ Φ_emb '' parent.image)`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

section PushDownChild

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Generic self-intersection invariants for a `SmoothCap4D`. -/
structure P1BStep2GenericCap (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b) : Prop where
  dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
    discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1
  transverse : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
    discCoreMap4D C.disc u = discCoreMap4D C.disc v →
    IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v
  no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
    discCoreMap4D C.disc u = discCoreMap4D C.disc v →
    discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w
  dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite

/-- Finite simple transverse regular-interior intersections of `C` with an embedded `FramedSurface`. -/
def P1BStep2GoodSurfaceHits (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b) (S : FramedSurface)
    (Φ_emb : complexTwoSpace → M) : Prop :=
  {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' S.image}.Finite ∧
  ∀ u : ClosedD2, C.disc.core u ∈ Φ_emb '' S.image →
    u.1 ∈ OpenD2 ∧
    (∀ v : ClosedD2, C.disc.core v = C.disc.core u → v = u) ∧
    ∃ x ∈ S.sites.regularInterior,
      Φ_emb (S.parametrization x) = C.disc.core u ∧
      p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C.disc) u.1 x ≠ 0

/-- Recursive `P1BStep2GoodSurfaceHits` across every surface stage, `.first` cap, and terminal boundary of `T`. -/
def P1BStep2GoodTowerHits (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b) :
    Tower → (complexTwoSpace → M) → Prop
  | .terminal g, Φ_emb => Disjoint (range C.disc.core) (Φ_emb '' g.support)
  | .attach (m := m) r h, Φ_emb =>
      P1BStep2GoodSurfaceHits orient C r.surface Φ_emb ∧
      (m = .partiallyCapped → ∀ p ∈ r.surface.sites.sites, P1BStep2GoodSurfaceHits orient C (r.cap p) Φ_emb) ∧
      (∀ i : r.Outlet, P1BStep2GoodTowerHits orient C (h i) Φ_emb)

/-- Support of all pieces of a tower strictly above its root surface (children and `.first` caps). -/
def p1bStep2_towerAboveRoot : Tower → Set complexTwoSpace
  | .terminal _ => ∅
  | .attach (m := m) r h =>
      (⋃ i : r.Outlet, (h i).support) ∪
      if m = .partiallyCapped then ⋃ p ∈ r.surface.sites.sites, (r.cap p).image else ∅

/-- Active push-down locus above the root surface (regular interiors and attaching seam points `z = I`
of all non-root stages and `.first` caps). Strictly disjoint from every terminal boundary circle! -/
def p1bStep2_towerActiveAboveRoot : Tower → Set complexTwoSpace
  | .terminal _ => ∅
  | .attach (m := m) r h =>
      (⋃ i : r.Outlet, (match h i with
        | .terminal _ => ∅
        | .attach r_i _ =>
            r_i.surface.parametrization '' r_i.surface.sites.regularInterior ∪
            {r.surface.parametrization (r.surface.sites.generatingCircle i.1.1.1 i.1.2 p1bStep2_unitI)}) ∪
        p1bStep2_towerActiveAboveRoot (h i)) ∪
      if m = .partiallyCapped then
        ⋃ p ∈ r.surface.sites.sites,
          (r.cap p).parametrization '' (r.cap p).sites.regularInterior ∪
          {r.surface.parametrization (r.surface.sites.generatingCircle p .first p1bStep2_unitI)}
      else ∅

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma p1bStep2_towerAboveRoot_compact (T : Tower) : IsCompact (p1bStep2_towerAboveRoot T) := by
  cases T with
  | terminal _ => exact isCompact_empty
  | @attach m r h =>
    refine (isCompact_iUnion fun i => (h i).compact_support).union ?_
    split_ifs
    · exact r.surface.sites.finite.isCompact_biUnion fun p _ => (r.cap p).isCompact_image
    · exact isCompact_empty

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma p1bStep2_towerAboveRoot_support_eq {m : StageType} (r : TowerStage m) (h : r.Outlet → Tower) :
    (Tower.attach r h).support = r.surface.image ∪ p1bStep2_towerAboveRoot (Tower.attach r h) := by
  rw [Tower.support, p1bStep2_towerAboveRoot]
  by_cases hm : m = .partiallyCapped
  · rw [r.support_eq_caps_union hm]; simp only [hm, ↓reduceIte]
    rw [union_assoc, union_comm (⋃ p ∈ r.surface.sites.sites, (r.cap p).image), ← union_assoc]
  · rw [r.support_of_single_sheet hm]; simp only [hm, ↓reduceIte, union_empty]

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma p1bStep2_towerAboveRoot_sub_interior {T : Tower} (hAdm : T.Admissible) :
    p1bStep2_towerAboveRoot T ⊆ T.interiorSupport := by
  cases T with
  | terminal _ => exact empty_subset _
  | @attach m r h =>
    refine union_subset (iUnion_subset fun i => hAdm.inside i) ?_
    split_ifs with hm
    · exact iUnion₂_subset fun p hp => (r.caps hm hp).trans (Tower.stageInterior_subset h)
    · exact empty_subset _

/-- Local congruence of `p1bStep2_surfaceOrientedSign4D` for an arbitrary orientation `orient`. -/
lemma p1bStep2_surfaceOrientedSign4D_congr_nhds_gen
    (orient : SmoothOrientation4D M) (S : FramedSurface) (Φ_emb : complexTwoSpace → M)
    {α α' : Euc2 → M} {u₀ : Euc2} (x_s : S.sites.ambientSurface)
    (hev : α' =ᶠ[𝓝 u₀] α) :
    p1bStep2_surfaceOrientedSign4D orient S Φ_emb α' u₀ x_s =
      p1bStep2_surfaceOrientedSign4D orient S Φ_emb α u₀ x_s := by
  unfold p1bStep2_surfaceOrientedSign4D
  split_ifs
  · exact p1bStep2_manifoldTransverseSign4D_congr_nhds orient hev EventuallyEq.rfl
  · exact congrArg Neg.neg (p1bStep2_manifoldTransverseSign4D_congr_nhds orient hev EventuallyEq.rfl)
  · rfl

/-- Helper: if `Φ` fixes an open set `O` containing `C.disc.core u`, then `Φ ∘ discCoreMap4D C =ᶠ[𝓝 u.1] discCoreMap4D C`. -/
lemma p1bStep2_diffeo_ev_eq_at
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (Φ : SmoothDiffeo4D M) {O : Set M} (hO_open : IsOpen O) (hΦ_O : ∀ x ∈ O, Φ x = x)
    {u : ClosedD2} (huO : C.disc.core u ∈ O) :
    (fun z => Φ (discCoreMap4D C.disc z)) =ᶠ[𝓝 u.1] discCoreMap4D C.disc := by
  have hcont : Continuous (discCoreMap4D C.disc) :=
    C.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
  have hmem : discCoreMap4D C.disc u.1 ∈ O := by rw [discCoreMap4D_eq_core C.disc u]; exact huO
  exact Filter.eventually_of_mem ((hO_open.preimage hcont).mem_nhds hmem) fun z hz => hΦ_O _ hz

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Helper: the seam point `z = Complex.I` on outlet `i` avoids every other outlet `j ≠ i`. -/
lemma p1bStep2_generatingCircle_I_not_mem_other_outlet
    (S : FramedSurface) {i j : S.Outlet} (hne : i ≠ j) :
    S.parametrization (S.sites.generatingCircle i.1.1 i.2 p1bStep2_unitI) ∉
      (S.outgoingBoundary j).support := by
  rw [(S.outgoingBoundary j).image_eq_range_circle]
  rintro ⟨z, hz⟩
  have hEq : (S.outgoingBoundary i).circle p1bStep2_unitI = (S.outgoingBoundary j).circle z := by
    rw [S.circle_outgoingBoundary i]; exact hz.symm
  obtain ⟨h1, h2⟩ := FramedSurface.outlet_overlap hEq
  have h2ne : i.2 ≠ j.2 := fun he => hne (Prod.ext h1 he)
  cases hi : i.2 <;> cases hj : j.2
  · exact h2ne (hi.trans hj.symm)
  · rw [hi, hj] at h2
    have hI : (Complex.I : ℂ) = 1 := congrArg Subtype.val (congrArg Prod.fst h2)
    have hre := congrArg Complex.re hI; simp at hre
  · rw [hi, hj] at h2
    have hI : (Complex.I : ℂ) = 1 := congrArg Subtype.val (congrArg Prod.snd h2)
    have hre := congrArg Complex.re hI; simp at hre
  · exact h2ne (hi.trans hj.symm)

/-- Helper: `P1BStep2GoodSurfaceHits` implies disjointness from boundary and all axis circles. -/
lemma p1bStep2_goodSurfaceHits_disj_boundary_axis
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} {S : FramedSurface} {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hΦ_inj : InjOn Φ_emb W_amb) (hS_sub : S.image ⊆ W_amb)
    (hGood : P1BStep2GoodSurfaceHits orient C S Φ_emb) :
    Disjoint (range C.disc.core) (Φ_emb '' S.attachingBoundary.support) ∧
    Disjoint (range C.disc.core) (Φ_emb '' (S.parametrization '' S.sites.axisCircles)) := by
  constructor
  · rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨y, hy, hEq⟩
    have hu : C.disc.core u ∈ Φ_emb '' S.image := ⟨y, S.attachingBoundary_subset_image hy, hEq⟩
    obtain ⟨_, _, x, hx_reg, hx_eq, _⟩ := hGood.2 u hu
    have hy_eq : S.parametrization x = y :=
      hΦ_inj (hS_sub (mem_image_of_mem _ hx_reg.1.1)) (hS_sub (S.attachingBoundary_subset_image hy)) (hx_eq.trans hEq.symm)
    rw [← S.image_boundary_eq_support] at hy
    obtain ⟨x', hx'_b, hx'_eq⟩ := hy
    have hxx : x = x' := S.embeddingOn_parametrization.injOn hx_reg.1.1
      (S.sites.boundary_subset_surface hx'_b) (hy_eq.trans hx'_eq.symm)
    exact hx_reg.1.2 (hxx ▸ hx'_b)
  · rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨_, ⟨x', hx'_ax, rfl⟩, hEq⟩
    have hx'_s := (S.sites.axisCircles_subset_interior hx'_ax).1
    have hu : C.disc.core u ∈ Φ_emb '' S.image := ⟨_, mem_image_of_mem _ hx'_s, hEq⟩
    obtain ⟨_, _, x, hx_reg, hx_eq, _⟩ := hGood.2 u hu
    have h1 := hΦ_inj (hS_sub (mem_image_of_mem _ hx_reg.1.1)) (hS_sub (mem_image_of_mem _ hx'_s)) (hx_eq.trans hEq.symm)
    have h2 := S.embeddingOn_parametrization.injOn hx_reg.1.1 hx'_s h1
    exact hx_reg.2 (h2 ▸ hx'_ax)

/-- Helper: `P1BStep2GoodSurfaceHits` holds trivially when `range C.disc.core` is disjoint from `Φ_emb '' S.image`. -/
lemma p1bStep2_goodSurfaceHits_of_disjoint
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} {S : FramedSurface} {Φ_emb : complexTwoSpace → M}
    (hDisj : Disjoint (range C.disc.core) (Φ_emb '' S.image)) :
    P1BStep2GoodSurfaceHits orient C S Φ_emb :=
  ⟨Set.finite_empty.subset fun u hu => (disjoint_left.mp hDisj (mem_range_self u) hu).elim,
   fun u hu => (disjoint_left.mp hDisj (mem_range_self u) hu).elim⟩

/-- Helper: `P1BStep2GoodTowerHits` holds trivially when `range C.disc.core` is disjoint from `Φ_emb '' T.support`. -/
lemma p1bStep2_goodTowerHits_of_disjoint
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} {T : Tower} {Φ_emb : complexTwoSpace → M}
    (hDisj : Disjoint (range C.disc.core) (Φ_emb '' T.support)) :
    P1BStep2GoodTowerHits orient C T Φ_emb := by
  induction T with
  | terminal g => exact hDisj
  | @attach m r h ih =>
    refine ⟨p1bStep2_goodSurfaceHits_of_disjoint orient (hDisj.mono_right (image_mono (r.body.trans (Tower.stage h)))),
      fun hm p hp => p1bStep2_goodSurfaceHits_of_disjoint orient
        (hDisj.mono_right (image_mono (((r.caps hm hp).trans r.nostrict).trans (Tower.stage h)))),
      fun i => ih i (hDisj.mono_right (image_mono (Tower.child_subset h i)))⟩

/-- Helper: `P1BStep2GoodSurfaceHits` implies `(range C.disc.core ∩ Φ_emb '' S.image).Finite`. -/
lemma p1bStep2_goodSurfaceHits_finite_inter
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} {S : FramedSurface} {Φ_emb : complexTwoSpace → M}
    (hGood : P1BStep2GoodSurfaceHits orient C S Φ_emb) :
    (range C.disc.core ∩ Φ_emb '' S.image).Finite :=
  (hGood.1.image C.disc.core).subset (by rintro _ ⟨⟨u, rfl⟩, hu⟩; exact ⟨u, hu, rfl⟩)

/-- Helper: `P1BStep2GoodTowerHits` implies `(range C.disc.core ∩ Φ_emb '' T.support).Finite`. -/
lemma p1bStep2_goodTowerHits_finite_support
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} {T : Tower} {Φ_emb : complexTwoSpace → M}
    (hGood : P1BStep2GoodTowerHits orient C T Φ_emb) :
    (range C.disc.core ∩ Φ_emb '' T.support).Finite := by
  induction T with
  | terminal g =>
    exact Set.finite_empty.subset fun y hy => (disjoint_left.mp hGood hy.1 hy.2).elim
  | @attach m r h ih =>
    have hSurf := p1bStep2_goodSurfaceHits_finite_inter orient hGood.1
    have hKids : (⋃ i : r.Outlet, (range C.disc.core ∩ Φ_emb '' (h i).support)).Finite :=
      Set.finite_iUnion fun i => ih i (hGood.2.2 i)
    have hCaps : (if m = .partiallyCapped then ⋃ p ∈ r.surface.sites.sites, (range C.disc.core ∩ Φ_emb '' (r.cap p).image) else ∅).Finite := by
      split_ifs with hm
      · exact r.surface.sites.finite.biUnion fun p hp => p1bStep2_goodSurfaceHits_finite_inter orient (hGood.2.1 hm p hp)
      · exact Set.finite_empty
    refine ((hSurf.union hCaps).union hKids).subset ?_
    rintro y ⟨hyC, ⟨z, hz, rfl⟩⟩
    rw [Tower.support] at hz
    rcases hz with hr | hkid
    · by_cases hm : m = .partiallyCapped
      · rw [r.support_eq_caps_union hm] at hr
        rcases hr with hs | hcap
        · exact Or.inl (Or.inl ⟨hyC, mem_image_of_mem _ hs⟩)
        · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcap
          exact Or.inl (Or.inr (by simp only [hm, ↓reduceIte]; exact mem_iUnion₂.mpr ⟨p, hp, ⟨hyC, mem_image_of_mem _ hzp⟩⟩))
      · rw [r.support_of_single_sheet hm] at hr
        exact Or.inl (Or.inl ⟨hyC, mem_image_of_mem _ hr⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hkid
      exact Or.inr (mem_iUnion.mpr ⟨i, ⟨hyC, mem_image_of_mem _ hi⟩⟩)

/-- Helper: `P1BStep2GoodSurfaceHits` is preserved under a diffeomorphism `Φ` fixing `Φ_emb '' S.image`
pointwise and fixing an open neighborhood `O` of `range C.disc.core ∩ Φ_emb '' S.image`. -/
lemma p1bStep2_goodSurfaceHits_of_diffeo_fix
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C C' : SmoothCap4D b} (Φ : SmoothDiffeo4D M)
    (hCo_pt : ∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u))
    {S : FramedSurface} {Φ_emb : complexTwoSpace → M}
    {O : Set M} (hO_open : IsOpen O) (hΦ_O : ∀ x ∈ O, Φ x = x)
    (hΦ_S : ∀ y ∈ Φ_emb '' S.image, Φ y = y)
    (hHits_O : range C.disc.core ∩ Φ_emb '' S.image ⊆ O)
    (hGood : P1BStep2GoodSurfaceHits orient C S Φ_emb) :
    P1BStep2GoodSurfaceHits orient C' S Φ_emb := by
  have hCore (u : ClosedD2) : C'.disc.core u = Φ (C.disc.core u) := by
    rw [← discCoreMap4D_eq_core C'.disc u, hCo_pt u.1, discCoreMap4D_eq_core C.disc u]
  have hSet : {u : ClosedD2 | C'.disc.core u ∈ Φ_emb '' S.image} =
      {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' S.image} := by
    ext u; simp only [Set.mem_ofPred_eq, hCore]
    constructor
    · intro hu; exact (Φ.injective (hΦ_S _ hu)).symm ▸ hu
    · intro hu; rw [hΦ_S _ hu]; exact hu
  refine ⟨hSet ▸ hGood.1, fun u hu => ?_⟩
  have huC : C.disc.core u ∈ Φ_emb '' S.image :=
    show u ∈ {v : ClosedD2 | C.disc.core v ∈ Φ_emb '' S.image} by rw [← hSet]; exact hu
  have huO : C.disc.core u ∈ O := hHits_O ⟨mem_range_self u, huC⟩
  have hEq : C'.disc.core u = C.disc.core u := (hCore u).trans (hΦ_O _ huO)
  have hev : discCoreMap4D C'.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc :=
    (Filter.EventuallyEq.of_eq (funext hCo_pt)).trans (p1bStep2_diffeo_ev_eq_at C Φ hO_open hΦ_O huO)
  obtain ⟨hu_open, hu_uniq, x, hx_reg, hx_eq, hx_sign⟩ := hGood.2 u huC
  refine ⟨hu_open, fun v hv => hu_uniq v (Φ.injective ((hCore v).symm.trans (hv.trans (hCore u)))),
    x, hx_reg, hx_eq.trans hEq.symm, ?_⟩
  rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient S Φ_emb x hev]; exact hx_sign

/-- Helper: `P1BStep2GoodTowerHits` is preserved under a diffeomorphism `Φ` fixing `Φ_emb '' T.support`
pointwise and fixing an open neighborhood `O` of `range C.disc.core ∩ Φ_emb '' T.support`. -/
lemma p1bStep2_goodTowerHits_of_diffeo_fix
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C C' : SmoothCap4D b} (Φ : SmoothDiffeo4D M)
    (hCo_pt : ∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u))
    {T : Tower} {Φ_emb : complexTwoSpace → M}
    {O : Set M} (hO_open : IsOpen O) (hΦ_O : ∀ x ∈ O, Φ x = x)
    (hΦ_T : ∀ y ∈ Φ_emb '' T.support, Φ y = y)
    (hHits_O : range C.disc.core ∩ Φ_emb '' T.support ⊆ O)
    (hGood : P1BStep2GoodTowerHits orient C T Φ_emb) :
    P1BStep2GoodTowerHits orient C' T Φ_emb := by
  induction T with
  | terminal g =>
    change Disjoint (range C'.disc.core) (Φ_emb '' g.support)
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hy
    have hCore : C'.disc.core u = Φ (C.disc.core u) := by
      rw [← discCoreMap4D_eq_core C'.disc u, hCo_pt u.1, discCoreMap4D_eq_core C.disc u]
    have hEq : C.disc.core u = C'.disc.core u := Φ.injective (hCore.symm.trans (hΦ_T _ hy).symm)
    exact disjoint_left.mp hGood (mem_range_self u) (hEq.symm ▸ hy)
  | @attach m r h ih =>
    have hR : r.surface.image ⊆ (Tower.attach r h).support := r.body.trans (Tower.stage h)
    refine ⟨p1bStep2_goodSurfaceHits_of_diffeo_fix orient Φ hCo_pt hO_open hΦ_O
        (fun y hy => hΦ_T y (image_mono hR hy)) (hHits_O.trans' (inter_subset_inter_right _ (image_mono hR))) hGood.1,
      fun hm p hp => ?_, fun i => ?_⟩
    · have hP : (r.cap p).image ⊆ (Tower.attach r h).support := ((r.caps hm hp).trans r.nostrict).trans (Tower.stage h)
      exact p1bStep2_goodSurfaceHits_of_diffeo_fix orient Φ hCo_pt hO_open hΦ_O
        (fun y hy => hΦ_T y (image_mono hP hy)) (hHits_O.trans' (inter_subset_inter_right _ (image_mono hP)))
        (hGood.2.1 hm p hp)
    · have hI : (h i).support ⊆ (Tower.attach r h).support := Tower.child_subset h i
      exact ih i (fun y hy => hΦ_T y (image_mono hI hy))
        (hHits_O.trans' (inter_subset_inter_right _ (image_mono hI))) (hGood.2.2 i)

set_option maxHeartbeats 3200000 in
/-- **Complete Child-to-Parent Surface Clearing (`p1bStep2_clear_childSurface_to_parent`)**:
Iterates `p1bStep2_pushOff_childFramedSurface_to_parent` over all finite crossings of `C` on `child`,
clearing `child` completely and landing an explicit disjoint list `new_pairs` of opposite-sign
transverse pairs on `parent.sites.torusInclusion o.1.1 (torusParam w)` while keeping `Z_prot`, `Ω_roomᶜ`,
an open neighborhood of `X_keep ∪ (range C.disc.core ∩ Φ_emb '' parent.image)`, collar germ, and
`discSelfInterSignSum` unchanged! -/
theorem p1bStep2_clear_childSurface_to_parent
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (parent child : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hPar_sub : parent.image ⊆ W_amb) (hChi_sub : child.image ⊆ W_amb)
    (hPar_inter_chi : parent.image ∩ child.image = child.attachingBoundary.support)
    (o : parent.Outlet)
    (hGerm : SameBoundaryGerm child.attachingBoundary.chart (parent.outgoingBoundary o).chart)
    {Ω_room Z_prot O_bdy X_keep : Set M}
    (hΩ_open : IsOpen Ω_room) (hChi_Ω : Φ_emb '' child.image ⊆ Ω_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hZ_disj_chiReg : Disjoint (closure Z_prot) (Φ_emb '' (child.parametrization '' child.sites.regularInterior)))
    (hqSeam_nclZ : Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI)) ∉ closure Z_prot)
    (hXkeep_fin : X_keep.Finite)
    (hXkeep_disj_chi : Disjoint X_keep (Φ_emb '' child.image))
    (hGen : P1BStep2GenericCap orient C)
    (hGood_chi : P1BStep2GoodSurfaceHits orient C child Φ_emb)
    (hGood_par : P1BStep2GoodSurfaceHits orient C parent Φ_emb) :
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_keep : Set M)
      (new_pairs : List (ClosedD2 × ClosedD2)),
      IsOpen O_keep ∧
      X_keep ∪ (range C.disc.core ∩ Φ_emb '' parent.image) ⊆ O_keep ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_keep, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) (Φ_emb '' child.image) ∧
      P1BStep2GoodSurfaceHits orient C' parent Φ_emb ∧
      (new_pairs.flatMap fun p => [p.1, p.2]).Nodup ∧
      Disjoint {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' parent.image}
        {u : ClosedD2 | u ∈ new_pairs.flatMap fun p => [p.1, p.2]} ∧
      {u : ClosedD2 | C'.disc.core u ∈ Φ_emb '' parent.image} =
        {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' parent.image} ∪
          {u : ClosedD2 | u ∈ new_pairs.flatMap fun p => [p.1, p.2]} ∧
      (∀ p ∈ new_pairs,
        ∃ w₁ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
        ∃ w₂ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
          let x₁ := parent.sites.torusInclusion o.1.1 (torusParam w₁)
          let x₂ := parent.sites.torusInclusion o.1.1 (torusParam w₂)
          x₁ ∈ parent.sites.regularInterior ∧ x₂ ∈ parent.sites.regularInterior ∧
          C'.disc.core p.1 = Φ_emb (parent.parametrization x₁) ∧
          C'.disc.core p.2 = Φ_emb (parent.parametrization x₂) ∧
          p1bStep2_surfaceOrientedSign4D orient parent Φ_emb (discCoreMap4D C'.disc) p.2.1 x₂ =
            - p1bStep2_surfaceOrientedSign4D orient parent Φ_emb (discCoreMap4D C'.disc) p.1.1 x₁) := by
  classical
  let q_seam : M := Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI))
  have hqSeam_att : q_seam ∈ Φ_emb '' child.attachingBoundary.support := by
    rw [hGerm.framedCircle_image_eq, (parent.outgoingBoundary o).image_eq_range_circle]
    exact ⟨_, ⟨p1bStep2_unitI, (parent.circle_outgoingBoundary o).symm ▸ rfl⟩, rfl⟩
  suffices hInd : ∀ (n : ℕ) (C : SmoothCap4D b),
      P1BStep2GenericCap orient C →
      ∀ (hGood_chi : P1BStep2GoodSurfaceHits orient C child Φ_emb),
      hGood_chi.1.toFinset.card = n →
      P1BStep2GoodSurfaceHits orient C parent Φ_emb →
      ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_keep : Set M)
        (new_pairs : List (ClosedD2 × ClosedD2)),
        IsOpen O_keep ∧
        X_keep ∪ (range C.disc.core ∩ Φ_emb '' parent.image) ⊆ O_keep ∧
        (∀ x ∉ Ω_room, Φ x = x) ∧
        (∀ x ∈ Z_prot, Φ x = x) ∧
        (∀ x ∈ O_keep, Φ x = x) ∧
        range C'.disc.framing = Φ '' range C.disc.framing ∧
        range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
        range C'.disc.core = Φ '' range C.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
        P1BStep2GenericCap orient C' ∧
        discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
        ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C'.disc.core) (Φ_emb '' child.image) ∧
        P1BStep2GoodSurfaceHits orient C' parent Φ_emb ∧
        (new_pairs.flatMap fun p => [p.1, p.2]).Nodup ∧
        Disjoint {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' parent.image}
          {u : ClosedD2 | u ∈ new_pairs.flatMap fun p => [p.1, p.2]} ∧
        {u : ClosedD2 | C'.disc.core u ∈ Φ_emb '' parent.image} =
          {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' parent.image} ∪
            {u : ClosedD2 | u ∈ new_pairs.flatMap fun p => [p.1, p.2]} ∧
        (∀ p ∈ new_pairs,
          ∃ w₁ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
          ∃ w₂ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
            let x₁ := parent.sites.torusInclusion o.1.1 (torusParam w₁)
            let x₂ := parent.sites.torusInclusion o.1.1 (torusParam w₂)
            x₁ ∈ parent.sites.regularInterior ∧ x₂ ∈ parent.sites.regularInterior ∧
            C'.disc.core p.1 = Φ_emb (parent.parametrization x₁) ∧
            C'.disc.core p.2 = Φ_emb (parent.parametrization x₂) ∧
            p1bStep2_surfaceOrientedSign4D orient parent Φ_emb (discCoreMap4D C'.disc) p.2.1 x₂ =
              - p1bStep2_surfaceOrientedSign4D orient parent Φ_emb (discCoreMap4D C'.disc) p.1.1 x₁) by
    exact hInd hGood_chi.1.toFinset.card C hGen hGood_chi rfl hGood_par
  intro n; induction n with
  | zero =>
    intro C hGen hGood_chi hcard hGood_par
    have hDisj : Disjoint (range C.disc.core) (Φ_emb '' child.image) := by
      rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hu
      have h0 := Finset.card_eq_zero.mp hcard
      exact Finset.notMem_empty u (h0 ▸ hGood_chi.1.mem_toFinset.mpr hu)
    refine ⟨SmoothDiffeo4D.refl M, C, univ, [], isOpen_univ, subset_univ _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      by change range C.disc.framing = id '' range C.disc.framing; simp, subset_union_left,
      by change range C.disc.core = id '' range C.disc.core; simp, fun _ => rfl, hGen, rfl, EventuallyEq.rfl,
      hDisj, hGood_par, List.nodup_nil, by simp, by simp, fun _ h => (List.not_mem_nil h).elim⟩
  | succ n ih =>
    intro C hGen hGood_chi hcard hGood_par
    have hne : hGood_chi.1.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y₀, hy₀_fs⟩ := hne
    have hy₀_chi : C.disc.core y₀ ∈ Φ_emb '' child.image := hGood_chi.1.mem_toFinset.mp hy₀_fs
    obtain ⟨hy₀_open, hy₀_uniq, x₀, hx₀_reg, hx₀_eq, hx₀_sign⟩ := hGood_chi.2 y₀ hy₀_chi
    have hqSeam_nC : q_seam ∉ range C.disc.core := fun h =>
      disjoint_left.mp (p1bStep2_goodSurfaceHits_disj_boundary_axis orient hΦ_inj hChi_sub hGood_chi).1 h hqSeam_att
    let X_chi_other : Set M := (range C.disc.core ∩ Φ_emb '' child.image) \ {C.disc.core y₀}
    let X_par_cur : Set M := range C.disc.core ∩ Φ_emb '' parent.image
    let X_forbid : Set M := X_chi_other ∪ X_par_cur ∪ X_keep
    have hXforb_fin : X_forbid.Finite :=
      (((p1bStep2_goodSurfaceHits_finite_inter orient hGood_chi).subset sdiff_subset).union
        (p1bStep2_goodSurfaceHits_finite_inter orient hGood_par)).union hXkeep_fin
    have hqSeam_nX : q_seam ∉ X_forbid := by
      rintro ((⟨⟨hC, _⟩, _⟩ | ⟨hC, _⟩) | hK)
      · exact hqSeam_nC hC
      · exact hqSeam_nC hC
      · exact disjoint_left.mp hXkeep_disj_chi hK (image_mono child.attachingBoundary_subset_image hqSeam_att)
    have hp_nX : C.disc.core y₀ ∉ X_forbid := by
      rintro ((⟨_, hne⟩ | ⟨_, ⟨y, hyP, hEq⟩⟩) | hK)
      · exact hne rfl
      · have h1 := hΦ_inj (hPar_sub hyP) (hChi_sub (mem_image_of_mem _ hx₀_reg.1.1)) (hEq.trans hx₀_eq.symm)
        have hmem : child.parametrization x₀ ∈ child.attachingBoundary.support :=
          hPar_inter_chi ▸ ⟨h1 ▸ hyP, mem_image_of_mem _ hx₀_reg.1.1⟩
        rw [← child.image_boundary_eq_support] at hmem
        obtain ⟨x', hx'_b, hx'_eq⟩ := hmem
        exact hx₀_reg.1.2 ((child.embeddingOn_parametrization.injOn hx₀_reg.1.1
          (child.sites.boundary_subset_surface hx'_b) hx'_eq.symm) ▸ hx'_b)
      · exact disjoint_left.mp hXkeep_disj_chi hK hy₀_chi
    obtain ⟨Φ₁, C₁, O_X1, y_pos, y_neg, x_pos, x_neg, hOX1_o, hX_OX1, hΦ₁_out, hΦ₁_Z, hΦ₁_OX1,
        hFr₁, hFr₁_s, hCo₁, hCo₁_pt, hdp₁, htr₁, hnt₁, hsi₁, hgerm₁, hChi₁,
        hypos_o, hyneg_o, hy_ne, hxpos_reg, hxneg_reg, ⟨w_p, hwp_m, hxp_eq⟩, ⟨w_n, hwn_m, hxn_eq⟩,
        hypos_eq, hyneg_eq, _, hqp_nPar, hqn_nPar, huniq_pos, huniq_neg, hPar₁,
        hsgn_pos_ne, hsgn_neg_eq⟩ :=
      p1bStep2_pushOff_childFramedSurface_to_parent orient C parent child hW_open hΦ_cd hΦ_inj hΦ_reg
        hPar_sub hChi_sub hPar_inter_chi o hGerm hΩ_open hChi_Ω hO_open hO_bdy hO_Z hK_Z
        hXforb_fin hZ_disj_chiReg hqSeam_nclZ hqSeam_nC hqSeam_nX hy₀_open hx₀_reg hx₀_eq.symm hy₀_uniq hx₀_sign
        (subset_union_left.trans subset_union_left) hp_nX hGen.dp_open hGen.transverse hGen.no_triple
    have hC₁_core (u : ClosedD2) : C₁.disc.core u = Φ₁ (C.disc.core u) := by
      rw [← discCoreMap4D_eq_core C₁.disc u, hCo₁_pt u.1, discCoreMap4D_eq_core C.disc u]
    have hGen₁ : P1BStep2GenericCap orient C₁ :=
      ⟨hdp₁, htr₁, hnt₁, hGen.dp_fin.subset fun p ⟨hne, hEq⟩ =>
        ⟨hne, Φ₁.injective ((hC₁_core p.1).symm.trans (hEq.trans (hC₁_core p.2)))⟩⟩
    have hChi₁_set : {u : ClosedD2 | C₁.disc.core u ∈ Φ_emb '' child.image} =
        {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' child.image} \ {y₀} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]
      constructor
      · intro hu
        have hm : C₁.disc.core u ∈ X_chi_other := by
          dsimp only [X_chi_other]; rw [← hChi₁]; exact ⟨mem_range_self u, hu⟩
        have hEq : C.disc.core u = C₁.disc.core u :=
          Φ₁.injective ((hC₁_core u).symm.trans (hΦ₁_OX1 _ (hX_OX1 (Or.inl (Or.inl hm)))).symm)
        exact ⟨hEq.symm ▸ hm.1.2, fun heq => hm.2 (hEq.symm.trans (congrArg C.disc.core heq))⟩
      · rintro ⟨hu, hne⟩
        have hm : C.disc.core u ∈ X_chi_other := ⟨⟨mem_range_self u, hu⟩, fun h => hne (hy₀_uniq u h)⟩
        rw [hC₁_core u, hΦ₁_OX1 _ (hX_OX1 (Or.inl (Or.inl hm)))]; exact hu
    have hGood_chi₁ : P1BStep2GoodSurfaceHits orient C₁ child Φ_emb := by
      refine ⟨hChi₁_set ▸ hGood_chi.1.subset sdiff_subset, fun u hu => ?_⟩
      have hu' : u ∈ {v : ClosedD2 | C.disc.core v ∈ Φ_emb '' child.image} \ {y₀} := hChi₁_set ▸ hu
      have hm : C.disc.core u ∈ X_chi_other := ⟨⟨mem_range_self u, hu'.1⟩, fun h => hu'.2 (hy₀_uniq u h)⟩
      have hOX : C.disc.core u ∈ O_X1 := hX_OX1 (Or.inl (Or.inl hm))
      have hEq : C₁.disc.core u = C.disc.core u := (hC₁_core u).trans (hΦ₁_OX1 _ hOX)
      have hev : discCoreMap4D C₁.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc :=
        (Filter.EventuallyEq.of_eq (funext hCo₁_pt)).trans (p1bStep2_diffeo_ev_eq_at C Φ₁ hOX1_o hΦ₁_OX1 hOX)
      obtain ⟨hu_open, hu_uniq, x, hx_reg, hx_eq, hx_sign⟩ := hGood_chi.2 u hu'.1
      refine ⟨hu_open, fun v hv => hu_uniq v (Φ₁.injective ((hC₁_core v).symm.trans (hv.trans (hC₁_core u)))),
        x, hx_reg, hx_eq.trans hEq.symm, ?_⟩
      rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient child Φ_emb x hev]; exact hx_sign
    have hcard₁ : hGood_chi₁.1.toFinset.card = n := by
      have hfs : hGood_chi₁.1.toFinset = hGood_chi.1.toFinset.erase y₀ := by
        ext u; simp only [Set.Finite.mem_toFinset, Finset.mem_erase, Set.mem_ofPred_eq]
        rw [show (C₁.disc.core u ∈ Φ_emb '' child.image) ↔ u ∈ {v | C.disc.core v ∈ Φ_emb '' child.image} \ {y₀} by
          exact Set.ext_iff.mp hChi₁_set u]
        simp [and_comm]
      rw [hfs, Finset.card_erase_of_mem hy₀_fs, hcard]; omega
    have hPar₁_set : {u : ClosedD2 | C₁.disc.core u ∈ Φ_emb '' parent.image} =
        {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' parent.image} ∪ {y_pos, y_neg} := by
      ext u; simp only [Set.mem_ofPred_eq, mem_union, mem_insert_iff, mem_singleton_iff]
      constructor
      · intro hu
        have hm : C₁.disc.core u ∈ X_par_cur ∪ {C₁.disc.core y_pos, C₁.disc.core y_neg} := by
          dsimp only [X_par_cur]; rw [← hPar₁]; exact ⟨mem_range_self u, hu⟩
        rcases hm with hOld | (hP | hN)
        · have hEq : C.disc.core u = C₁.disc.core u :=
            Φ₁.injective ((hC₁_core u).symm.trans (hΦ₁_OX1 _ (hX_OX1 (Or.inl (Or.inr hOld)))).symm)
          exact Or.inl (hEq.symm ▸ hOld.2)
        · exact Or.inr (Or.inl (huniq_pos u hP))
        · exact Or.inr (Or.inr (huniq_neg u hN))
      · rintro (hu | (rfl | rfl))
        · rw [hC₁_core u, hΦ₁_OX1 _ (hX_OX1 (Or.inl (Or.inr ⟨mem_range_self u, hu⟩)))]; exact hu
        · rw [hypos_eq]; exact mem_image_of_mem _ (mem_image_of_mem _ hxpos_reg.1.1)
        · rw [hyneg_eq]; exact mem_image_of_mem _ (mem_image_of_mem _ hxneg_reg.1.1)
    have hPar₁_disj : y_pos ∉ {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' parent.image} ∧
        y_neg ∉ {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' parent.image} := by
      constructor
      · intro hu; apply hqp_nPar
        rw [hC₁_core y_pos, hΦ₁_OX1 _ (hX_OX1 (Or.inl (Or.inr ⟨mem_range_self y_pos, hu⟩)))]; exact ⟨mem_range_self y_pos, hu⟩
      · intro hu; apply hqn_nPar
        rw [hC₁_core y_neg, hΦ₁_OX1 _ (hX_OX1 (Or.inl (Or.inr ⟨mem_range_self y_neg, hu⟩)))]; exact ⟨mem_range_self y_neg, hu⟩
    have hGood_par₁ : P1BStep2GoodSurfaceHits orient C₁ parent Φ_emb := by
      refine ⟨hPar₁_set ▸ hGood_par.1.union ((finite_singleton y_neg).insert y_pos), fun u hu => ?_⟩
      have hu' : u ∈ {v : ClosedD2 | C.disc.core v ∈ Φ_emb '' parent.image} ∪ {y_pos, y_neg} := hPar₁_set ▸ hu
      rcases hu' with huC | (rfl | rfl)
      · have hOX : C.disc.core u ∈ O_X1 := hX_OX1 (Or.inl (Or.inr ⟨mem_range_self u, huC⟩))
        have hEq : C₁.disc.core u = C.disc.core u := (hC₁_core u).trans (hΦ₁_OX1 _ hOX)
        have hev : discCoreMap4D C₁.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc :=
          (Filter.EventuallyEq.of_eq (funext hCo₁_pt)).trans (p1bStep2_diffeo_ev_eq_at C Φ₁ hOX1_o hΦ₁_OX1 hOX)
        obtain ⟨hu_open, hu_uniq, x, hx_reg, hx_eq, hx_sign⟩ := hGood_par.2 u huC
        refine ⟨hu_open, fun v hv => hu_uniq v (Φ₁.injective ((hC₁_core v).symm.trans (hv.trans (hC₁_core u)))),
          x, hx_reg, hx_eq.trans hEq.symm, ?_⟩
        rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient parent Φ_emb x hev]; exact hx_sign
      · exact ⟨hypos_o, huniq_pos, x_pos, hxpos_reg, hypos_eq.symm, hsgn_pos_ne⟩
      · exact ⟨hyneg_o, huniq_neg, x_neg, hxneg_reg, hyneg_eq.symm, by rw [hsgn_neg_eq]; exact neg_ne_zero.mpr hsgn_pos_ne⟩
    -- Recurse on `(n, C₁)`!
    obtain ⟨Φ₂, C', O_k2, rest_pairs, hOk2_o, hXk2_sub, hΦ₂_out, hΦ₂_Z, hΦ₂_Ok2,
        hFr₂, hFr₂_s, hCo₂, hCo₂_pt, hGen', hsi₂, hgerm₂, hChi_clear, hGood_par',
        hnd_rest, hdisj_rest, hPar'_set, hpairs_rest⟩ :=
      ih C₁ hGen₁ hGood_chi₁ hcard₁ hGood_par₁
    have hC'_core (u : ClosedD2) : C'.disc.core u = Φ₂ (C₁.disc.core u) := by
      rw [← discCoreMap4D_eq_core C'.disc u, hCo₂_pt u.1, discCoreMap4D_eq_core C₁.disc u]
    have hPos_Ok2 : C₁.disc.core y_pos ∈ O_k2 :=
      hXk2_sub (Or.inr ⟨mem_range_self y_pos, hypos_eq ▸ mem_image_of_mem _ (mem_image_of_mem _ hxpos_reg.1.1)⟩)
    have hNeg_Ok2 : C₁.disc.core y_neg ∈ O_k2 :=
      hXk2_sub (Or.inr ⟨mem_range_self y_neg, hyneg_eq ▸ mem_image_of_mem _ (mem_image_of_mem _ hxneg_reg.1.1)⟩)
    have hPos_eq' : C'.disc.core y_pos = C₁.disc.core y_pos := (hC'_core y_pos).trans (hΦ₂_Ok2 _ hPos_Ok2)
    have hNeg_eq' : C'.disc.core y_neg = C₁.disc.core y_neg := (hC'_core y_neg).trans (hΦ₂_Ok2 _ hNeg_Ok2)
    have hPos_ev' : discCoreMap4D C'.disc =ᶠ[𝓝 y_pos.1] discCoreMap4D C₁.disc :=
      (Filter.EventuallyEq.of_eq (funext hCo₂_pt)).trans (p1bStep2_diffeo_ev_eq_at C₁ Φ₂ hOk2_o hΦ₂_Ok2 hPos_Ok2)
    have hNeg_ev' : discCoreMap4D C'.disc =ᶠ[𝓝 y_neg.1] discCoreMap4D C₁.disc :=
      (Filter.EventuallyEq.of_eq (funext hCo₂_pt)).trans (p1bStep2_diffeo_ev_eq_at C₁ Φ₂ hOk2_o hΦ₂_Ok2 hNeg_Ok2)
    have hXpar_C1 : X_par_cur ⊆ range C₁.disc.core ∩ Φ_emb '' parent.image := by rw [hPar₁]; exact subset_union_left
    refine ⟨Φ₁.trans Φ₂, C', O_X1 ∩ O_k2, (y_pos, y_neg) :: rest_pairs, hOX1_o.inter hOk2_o,
      subset_inter (union_subset (subset_union_right.trans hX_OX1) ((subset_union_right.trans subset_union_left).trans hX_OX1))
        (union_subset (subset_union_left.trans hXk2_sub) (hXpar_C1.trans (subset_union_right.trans hXk2_sub))),
      fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
      fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΦ₂_Z x hx],
      fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX1 x hx.1, hΦ₂_Ok2 x hx.2],
      by rw [hFr₂, hFr₁, ← image_comp]; rfl,
      hFr₂_s.trans (union_subset hFr₁_s subset_union_right),
      by rw [hCo₂, hCo₁, ← image_comp]; rfl,
      fun u => by change discCoreMap4D C'.disc u = Φ₂ (Φ₁ (discCoreMap4D C.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
      hGen', hsi₂.trans hsi₁, hgerm₂.trans hgerm₁, hChi_clear, hGood_par', ?_, ?_, ?_, ?_⟩
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      have hpy_nrest : y_pos ∉ rest_pairs.flatMap fun p => [p.1, p.2] :=
        disjoint_left.mp hdisj_rest (show y_pos ∈ {u : ClosedD2 | C₁.disc.core u ∈ Φ_emb '' parent.image} by rw [hPar₁_set]; simp)
      have hny_nrest : y_neg ∉ rest_pairs.flatMap fun p => [p.1, p.2] :=
        disjoint_left.mp hdisj_rest (show y_neg ∈ {u : ClosedD2 | C₁.disc.core u ∈ Φ_emb '' parent.image} by rw [hPar₁_set]; simp)
      exact ⟨by simp [hy_ne, hpy_nrest], hny_nrest, hnd_rest⟩
    · rw [disjoint_left]; intro u hu hm
      simp only [Set.mem_ofPred_eq, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons] at hm
      rcases hm with rfl | rfl | hrest
      · exact hPar₁_disj.1 hu
      · exact hPar₁_disj.2 hu
      · exact disjoint_left.mp hdisj_rest (show u ∈ {v : ClosedD2 | C₁.disc.core v ∈ Φ_emb '' parent.image} by
          rw [hPar₁_set]; exact Or.inl hu) hrest
    · rw [hPar'_set, hPar₁_set]; ext u
      simp only [Set.mem_ofPred_eq, mem_union, mem_insert_iff, mem_singleton_iff, List.flatMap_cons,
        List.cons_append, List.nil_append, List.mem_cons]
      tauto
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · refine ⟨w_p, hwp_m, w_n, hwn_m, hxp_eq ▸ hxpos_reg, hxn_eq ▸ hxneg_reg,
          hPos_eq'.trans (hxp_eq ▸ hypos_eq), hNeg_eq'.trans (hxn_eq ▸ hyneg_eq), ?_⟩
        rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient parent Φ_emb _ hNeg_ev',
          p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient parent Φ_emb _ hPos_ev']
        rw [← hxp_eq, ← hxn_eq]; exact hsgn_neg_eq
      · exact hpairs_rest p hrest

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma p1bStep2_towerActiveAboveRoot_sub_aboveRoot {T : Tower} (hAdm : T.Admissible) :
    p1bStep2_towerActiveAboveRoot T ⊆ p1bStep2_towerAboveRoot T := by
  induction T with
  | terminal _ => exact Subset.rfl
  | @attach m r h ih =>
    rw [p1bStep2_towerActiveAboveRoot, p1bStep2_towerAboveRoot]
    refine union_subset_union (iUnion_mono fun i => ?_) ?_
    · have hSub := ih i (hAdm.sub i)
      have hAbv : p1bStep2_towerAboveRoot (h i) ⊆ (h i).support :=
        (p1bStep2_towerAboveRoot_sub_interior (hAdm.sub i)).trans (h i).nostrict
      refine union_subset ?_ (hSub.trans hAbv)
      cases hhi : h i with
      | terminal _ => exact empty_subset _
      | attach r_i h_i =>
        refine union_subset ?_ ?_
        · exact (image_mono (by exact fun _ hx => hx.1.1)).trans (r_i.body.trans (Tower.stage h_i))
        · rw [singleton_subset_iff]
          have hout : r.surface.parametrization (r.surface.sites.generatingCircle i.1.1.1 i.1.2 p1bStep2_unitI) ∈
              (r.outletCircle i).support := by
            rw [(r.outletCircle i).image_eq_range_circle]
            exact ⟨p1bStep2_unitI, by rw [TowerStage.outletCircle, r.surface.circle_outgoingBoundary i.1]; rfl⟩
          have hatt : r.surface.parametrization (r.surface.sites.generatingCircle i.1.1.1 i.1.2 p1bStep2_unitI) ∈
              (h i).attachingBoundary.support := (hAdm.entry i).framedCircle_image_eq.symm ▸ hout
          exact hhi ▸ (h i).inlet_subset hatt
    · split_ifs with hm
      · exact iUnion₂_mono fun p hp => union_subset (image_mono (by exact fun _ hx => hx.1.1)) (by
          rw [singleton_subset_iff]
          have hout : r.surface.parametrization (r.surface.sites.generatingCircle p .first p1bStep2_unitI) ∈
              (r.surface.outgoingBoundary (⟨p, hp⟩, .first)).support := by
            rw [(r.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle]
            exact ⟨p1bStep2_unitI, by rw [r.surface.circle_outgoingBoundary (⟨p, hp⟩, .first)]; rfl⟩
          exact (r.cap p).attachingBoundary_subset_image ((r.boundaryMatches hm ⟨p, hp⟩).framedCircle_image_eq.symm ▸ hout))
      · exact Subset.rfl

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma p1bStep2_terminalBoundary_disj_activeAboveRoot {T : Tower} (hAdm : T.Admissible) (t : T.Terminal) :
    Disjoint (T.terminalBoundary t).support (p1bStep2_towerActiveAboveRoot T) := by
  induction T with
  | terminal _ => exact disjoint_bot_right
  | @attach m r h ih =>
    rcases t with ⟨i₀, t₀⟩
    have ht_sub : ((h i₀).terminalBoundary t₀).support ⊆ (h i₀).support := (h i₀).outlet_subset t₀
    change Disjoint ((h i₀).terminalBoundary t₀).support (p1bStep2_towerActiveAboveRoot (Tower.attach r h))
    rw [p1bStep2_towerActiveAboveRoot, disjoint_union_right]
    refine ⟨disjoint_iUnion_right.mpr fun i => disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
    · cases hhi : h i with
      | terminal _ => exact disjoint_bot_right
      | attach r_i h_i =>
        have hAdm_i : (Tower.attach r_i h_i).Admissible := hhi ▸ hAdm.sub i
        rw [disjoint_union_right]
        by_cases hEq : i = i₀
        · subst hEq
          have ht₀_sub : ((Tower.attach r_i h_i).terminalBoundary (hhi ▸ t₀)).support = ((h i).terminalBoundary t₀).support :=
            (show ∀ (T' : Tower) (he : h i = T'), (T'.terminalBoundary (he ▸ t₀)).support = ((h i).terminalBoundary t₀).support
              from by rintro _ rfl; rfl) _ hhi
          refine ⟨?_, ?_⟩
          · rw [← ht₀_sub, disjoint_left]; rintro x hx ⟨u, hu, rfl⟩
            rcases hcast : (hhi ▸ t₀ : (Tower.attach r_i h_i).Terminal) with ⟨k₀, t₁⟩
            rw [hcast] at hx
            have hk₀ : r_i.surface.parametrization u ∈ (h_i k₀).support := (h_i k₀).outlet_subset t₁ hx
            have hct : r_i.surface.parametrization u ∈ (h_i k₀).attachingBoundary.support :=
              hAdm_i.contact k₀ ▸ ⟨r_i.body (mem_image_of_mem _ hu.1.1), hk₀⟩
            rw [(hAdm_i.entry k₀).framedCircle_image_eq, (r_i.outletCircle k₀).image_eq_range_circle] at hct
            obtain ⟨v, hv⟩ := hct
            have hEqv : r_i.surface.parametrization (r_i.surface.sites.generatingCircle k₀.1.1.1 k₀.1.2 v) =
                r_i.surface.parametrization u := by
              rw [← hv, TowerStage.outletCircle, r_i.surface.circle_outgoingBoundary k₀.1]; rfl
            have hu_eq := r_i.surface.embeddingOn_parametrization.injOn
              (r_i.surface.sites.axisCircles_subset_interior (r_i.surface.sites.generatingCircle_axisCircles k₀.1.1.2 k₀.1.2 v)).1
              hu.1.1 hEqv
            exact hu.2 (hu_eq ▸ r_i.surface.sites.generatingCircle_axisCircles k₀.1.1.2 k₀.1.2 v)
          · rw [← ht₀_sub, disjoint_singleton_right]
            intro hmem
            have hout : r.surface.parametrization (r.surface.sites.generatingCircle i.1.1.1 i.1.2 p1bStep2_unitI) ∈
                (r.outletCircle i).support := by
              rw [(r.outletCircle i).image_eq_range_circle]
              exact ⟨p1bStep2_unitI, by rw [TowerStage.outletCircle, r.surface.circle_outgoingBoundary i.1]; rfl⟩
            have hatt : r.surface.parametrization (r.surface.sites.generatingCircle i.1.1.1 i.1.2 p1bStep2_unitI) ∈
                (Tower.attach r_i h_i).attachingBoundary.support :=
              hhi ▸ ((hAdm.entry i).framedCircle_image_eq.symm ▸ hout)
            exact (hAdm_i.prior (hhi ▸ t₀) hmem).2 hatt
        · have hSib := hAdm.sibling_interior_disjoint hEq
          have hReg_int : r_i.surface.parametrization '' r_i.surface.sites.regularInterior ⊆ (h i).interiorSupport := by
            rintro _ ⟨u, hu, rfl⟩
            have h1 : r_i.surface.parametrization u ∈ r_i.surface.interiorImage := by
              rw [r_i.surface.interiorImage_eq_image]; exact mem_image_of_mem _ hu.1
            exact hhi.symm ▸ Tower.stageInterior_subset h_i (Or.inl h1)
          refine ⟨hSib.symm.mono ht_sub hReg_int, ?_⟩
          rw [disjoint_singleton_right]; intro hmem
          have hout : r.surface.parametrization (r.surface.sites.generatingCircle i.1.1.1 i.1.2 p1bStep2_unitI) ∈
              (r.outletCircle i).support := by
            rw [(r.outletCircle i).image_eq_range_circle]
            exact ⟨p1bStep2_unitI, by rw [TowerStage.outletCircle, r.surface.circle_outgoingBoundary i.1]; rfl⟩
          have hct : r.surface.parametrization (r.surface.sites.generatingCircle i.1.1.1 i.1.2 p1bStep2_unitI) ∈
              (h i₀).attachingBoundary.support :=
            hAdm.contact i₀ ▸ ⟨r.nostrict (r.tips i hout), ht_sub hmem⟩
          rw [(hAdm.entry i₀).framedCircle_image_eq] at hct
          exact p1bStep2_generatingCircle_I_not_mem_other_outlet r.surface (fun h => hEq (Subtype.ext h)) hct
    · by_cases hEq : i = i₀
      · subst hEq; exact ih i (hAdm.sub i) t₀
      · exact (hAdm.sibling_interior_disjoint hEq).symm.mono ht_sub
          ((p1bStep2_towerActiveAboveRoot_sub_aboveRoot (hAdm.sub i)).trans
            (p1bStep2_towerAboveRoot_sub_interior (hAdm.sub i)))
    · split_ifs with hm
      · refine disjoint_iUnion₂_right.mpr fun p hp => disjoint_union_right.mpr ⟨?_, ?_⟩
        · rw [disjoint_left]; rintro x hx ⟨u, hu, rfl⟩
          have hint : (r.cap p).parametrization u ∈ (r.cap p).interiorImage := by
            rw [(r.cap p).interiorImage_eq_image]; exact mem_image_of_mem _ hu.1
          have hct : (r.cap p).parametrization u ∈ (h i₀).attachingBoundary.support :=
            hAdm.contact i₀ ▸ ⟨(r.caps hm hp).trans r.nostrict hint.1, ht_sub hx⟩
          have hInR : (r.cap p).parametrization u ∈ r.surface.image :=
            (r.surface.outgoingBoundary_subset_interior i₀.1 ((hAdm.entry i₀).framedCircle_image_eq ▸ hct)).1
          exact disjoint_left.mp (r.disjointFromSurface hm p hp) hInR hint
        · rw [disjoint_singleton_right]; intro hmem
          have hout : r.surface.parametrization (r.surface.sites.generatingCircle p .first p1bStep2_unitI) ∈
              (r.surface.outgoingBoundary (⟨p, hp⟩, .first)).support := by
            rw [(r.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle]
            exact ⟨p1bStep2_unitI, by rw [r.surface.circle_outgoingBoundary (⟨p, hp⟩, .first)]; rfl⟩
          have hct : r.surface.parametrization (r.surface.sites.generatingCircle p .first p1bStep2_unitI) ∈
              (h i₀).attachingBoundary.support :=
            hAdm.contact i₀ ▸ ⟨r.nostrict (r.direct _ hout), ht_sub hmem⟩
          rw [(hAdm.entry i₀).framedCircle_image_eq] at hct
          have hne : (⟨p, hp⟩, TorusFactor.first) ≠ i₀.1 := fun heq => by
            rcases i₀.2 with hunc | hsec
            · exact StageType.noConfusion (hm.symm.trans hunc)
            · exact TorusFactor.noConfusion ((congrArg Prod.snd heq).trans hsec)
          exact p1bStep2_generatingCircle_I_not_mem_other_outlet r.surface (i := (⟨p, hp⟩, .first)) (j := i₀.1) hne hct
      · exact disjoint_bot_right

end PushDownChild

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_clear_childSurface_to_parent
