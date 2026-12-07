import Poincare4DModern.Core.BKKPR17_18CapArcCorePushDown4D
import Poincare4DModern.Core.BKKPR17_18CoreFixedNormalThinning4D
import Poincare4DModern.Core.BKKPR17_18TripleFreeCaps4D

/-! Controlled relative general position of a single moving smooth cap
against finitely many fixed framed guide discs. The cap's whole open
base framing stays in the chosen open room. A finite forbidden point
set is avoided, and no self-double point lies on a guide core. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

private lemma genericCap_self_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (x y : ClosedD2) (hne : x ≠ y) (heq : C.disc.core x = C.disc.core y) :
    ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
  suffices hs : ∀ a c : ClosedD2, a ≠ c → C.disc.core a = C.disc.core c → ‖(a : Euc2)‖ < 1 from
    ⟨hs x y hne heq,hs y x hne.symm heq.symm⟩
  intro a c hne' hEq
  by_contra h
  have ha : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt h)
  have hEq' : C.zeroSheetPush a.1 = C.zeroSheetPush c.1 :=
    (C.zeroSheetPush_eq_core a).trans (hEq.trans (C.zeroSheetPush_eq_core c).symm)
  exact hne' (Subtype.ext (C.zeroSheetPush_boundary_unique ha c.2 hEq').symm)

/-- The cap's full framing is contained in the union of its open-base
image and its attaching boundary, including the normal edge. -/
private lemma genericCap_range_sub
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) {V : Set M}
    (hV : D.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V) :
    range D.framing ⊆ V ∪ range b.map := by
  rintro _ ⟨p,rfl⟩
  by_cases hp : (p.1 : Euc2) ∈ OpenD2
  · exact Or.inl (hV ⟨p,hp,rfl⟩)
  · have hn : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
      (le_of_not_gt (fun h => hp (mem_ball_zero_iff.mpr h)))
    let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hn⟩
    exact Or.inr ⟨q,(D.agrees_boundary q).symm⟩

private lemma genericCap_pair_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (h₁ : Disjoint (range D₁.framing) (range b₂.map))
    (h₂ : Disjoint (range D₂.framing) (range b₁.map))
    (x y : ClosedD2) (heq : D₁.core x = D₂.core y) :
    ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
  constructor
  · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun h1 => ?_
    let p : attachingRegion := ⟨(x,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr h1⟩
    exact Set.disjoint_left.mp h₂ (D₂.range_core_subset ⟨y,rfl⟩) ⟨p,(D₁.agrees_boundary p).symm.trans heq⟩
  · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) fun h1 => ?_
    let p : attachingRegion := ⟨(y,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr h1⟩
    exact Set.disjoint_left.mp h₁ (D₁.range_core_subset ⟨x,rfl⟩) ⟨p,(D₂.agrees_boundary p).symm.trans heq.symm⟩

/-- Relative genericity of a single moving cap, with all protected
points excluded from its **full** framing and any additional finite
point set excluded from its core. The fixed guiding sheets do not
move. All moving/guide intersections are transverse and finite, and
no such intersection has two moving-cap preimages. -/
theorem exists_relative_genericCap_for_fixedGuides
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b) {n : ℕ} {bF : Fin n → FramedDiskBoundary M K}
    (F : ∀ j, CInfFramedDisc (bF j))
    (V Z Z_avoid : Set M) (hVo : IsOpen V)
    (hD_V : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V)
    (hVK : Disjoint V K) (hVb : Disjoint V (range b.map))
    (hVF : ∀ j, Disjoint V (range (bF j).map))
    (hFb : ∀ j, Disjoint (range (F j).framing) (range b.map))
    (hVZ : Disjoint V Z) (hbZ : Disjoint (range b.map) Z)
    (hZfin : Z_avoid.Finite) (hZb : Disjoint Z_avoid (range b.map)) :
    ∃ D' : SmoothCap4D b,
      range D'.disc.framing ⊆ V ∪ range b.map ∧
      D'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V ∧
      (∀ p : attachingRegion, D'.disc.framing p.1 = D.disc.framing p.1) ∧
      Disjoint (range D'.disc.framing) Z ∧ Disjoint (range D'.disc.core) Z_avoid ∧
      (∀ x y : ClosedD2, x ≠ y → D'.disc.core x = D'.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.disc.core p.1 = D'.disc.core p.2}.Finite ∧
      (∀ j (x y : ClosedD2), D'.disc.core x = (F j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D (F j)) x.1 y.1 ≠ 0) ∧
      (∀ j, {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (F j).core p.2}.Finite) ∧
      (∀ j, Disjoint (range D'.disc.framing) (range (bF j).map)) ∧
      (∀ j (x y z : ClosedD2), x ≠ y → D'.disc.core x = D'.disc.core y → D'.disc.core x ≠ (F j).core z) ∧
      (∀ j (y : Euc2), y ∈ ClosedD2 → discCoreMap4D D'.disc y ∈ range (F j).core →
        ∀ x : ClosedD2, D'.disc.core x = discCoreMap4D D'.disc y → x.1 = y) := by
  classical
  let E0 : Fin 0 → Euc2 → M := Fin.elim0
  obtain ⟨C₁,_,_,_,hC₁V,hC₁self,_,_,_⟩ := exists_transverse_cap_perturbation D
    (E := E0) (KE := fun _ => ∅) (UE := fun _ => univ)
    (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) (fun l => Fin.elim0 l)
    (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) V hVo hD_V hVK hVb
  have hC₁range := genericCap_range_sub C₁.disc hC₁V
  have hB_F (j : Fin n) : Disjoint (range b.map) (range (bF j).map) :=
    (hFb j).symm.mono_right (by rintro _ ⟨p,rfl⟩; exact ⟨p.1,(F j).agrees_boundary p⟩)
  have hC₁F (j : Fin n) : Disjoint (range C₁.disc.framing) (range (bF j).map) :=
    ((hVF j).union_left (hB_F j)).mono_left hC₁range
  have hC₁int : Disjoint (C₁.disc.framing '' handleInterior) (range b.map) :=
    C₁.open_disj_bdy.mono_left (image_mono (fun _ h => h.1))
  have hC₁sign : ∀ x y : ClosedD2, x ≠ y → C₁.disc.core x = C₁.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D C₁.disc) x.1 y.1 ≠ 0 := by
    intro x y hne heq
    have hEq : discCoreMap4D C₁.disc x.1 = discCoreMap4D C₁.disc y.1 :=
      (C₁.zeroSheetPush_eq_core x).trans (heq.trans (C₁.zeroSheetPush_eq_core y).symm)
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mpr
      (hC₁self x x.2 y y.2 (fun h => hne (Subtype.ext h)))
  let S : Fin 0 → CInfFramedSphere M K := Fin.elim0
  obtain ⟨D₂,hD₂sub,hD₂int,hD₂bij,hD₂open,hD₂Z,⟨e₂,he₂⟩,_,hD₂pair⟩ :=
    disc_make_transverse_to_discs_and_avoid orient orient.chartSign_locallyConstant S F
      hZfin hZb (fun l => Fin.elim0 l) hFb C₁.disc C₁.bij_fderiv hC₁int hC₁F
      (genericCap_self_open C₁) hC₁sign (fun l => Fin.elim0 l)
  have hD₂self : ∀ x y : ClosedD2, x ≠ y → D₂.core x = D₂.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 ≠ 0 := by
    intro x y hne heq
    let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₂.core p.1 = D₂.core p.2} := ⟨(x,y),hne,heq⟩
    have h := he₂ (e₂.symm q)
    rw [Equiv.apply_symm_apply] at h
    change manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 = _ at h
    rw [h]
    exact hC₁sign _ _ (e₂.symm q).2.1 (e₂.symm q).2.2
  obtain ⟨D₃,hD₃sub,hD₃int,hD₃bij,hD₃open,hD₃Z,⟨e₃,he₃⟩,_,hD₃pairEq,_,_,hD₃noE⟩ :=
    disc_eliminate_bad_self_dp orient orient.chartSign_locallyConstant S F hZfin
      (fun l => Fin.elim0 l) hFb D₂ hD₂bij (hC₁int.mono_left hD₂int)
      (fun j => (hC₁F j).mono_left hD₂sub) hD₂open hD₂Z hD₂self (fun l => Fin.elim0 l) hD₂pair
  have hD₃self : ∀ x y : ClosedD2, x ≠ y → D₃.core x = D₃.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D D₃) x.1 y.1 ≠ 0 := by
    intro x y hne heq
    let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₃.core p.1 = D₃.core p.2} := ⟨(x,y),hne,heq⟩
    have h := he₃ (e₃.symm q)
    rw [Equiv.apply_symm_apply] at h
    change manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D D₃) x.1 y.1 = _ at h
    rw [h]
    exact hD₂self _ _ (e₃.symm q).2.1 (e₃.symm q).2.2
  have hD₃pair : ∀ j (x y : ClosedD2), D₃.core x = (F j).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D (F j)) x.1 y.1 ≠ 0 := by
    intro j x y heq
    obtain ⟨e,he⟩ := hD₃pairEq j
    let q : {p : ClosedD2 × ClosedD2 | D₃.core p.1 = (F j).core p.2} := ⟨(x,y),heq⟩
    have h := he (e.symm q)
    rw [Equiv.apply_symm_apply] at h
    change manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D (F j)) x.1 y.1 = _ at h
    rw [h]
    exact hD₂pair j _ _ (e.symm q).2
  obtain ⟨R,hRsub,hRopen,hRbij,_,hRzero,hRcore⟩ := D₃.exists_coreFixed_strictNormalThinning hD₃bij
  have hRV : R.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V :=
    hRopen.trans (hD₃int.trans (hD₂int.trans ((image_mono (fun _ h => h.1)).trans hC₁V)))
  let C' : SmoothCap4D b := ⟨R,hRbij,hVb.mono_left hRV⟩
  have hRRange : range C'.disc.framing ⊆ V ∪ range b.map := genericCap_range_sub R hRV
  have hRF (j : Fin n) : Disjoint (range C'.disc.framing) (range (bF j).map) :=
    (hC₁F j).mono_left (hRsub.trans (hD₃sub.trans hD₂sub))
  have hRCoreRange : range R.core = range D₃.core := by
    ext q
    simp only [mem_range]
    constructor
    · rintro ⟨u,rfl⟩; exact ⟨u,(hRcore u).symm⟩
    · rintro ⟨u,rfl⟩; exact ⟨u,hRcore u⟩
  have hRself : ∀ x y : ClosedD2, x ≠ y → R.core x = R.core y →
      manifoldTransverseSign4D orient (discCoreMap4D R) (discCoreMap4D R) x.1 y.1 ≠ 0 := by
    intro x y hne heq
    rw [hRzero]
    rw [hRcore x,hRcore y] at heq
    exact hD₃self x y hne heq
  have hRpair : ∀ j (x y : ClosedD2), R.core x = (F j).core y →
      manifoldTransverseSign4D orient (discCoreMap4D R) (discCoreMap4D (F j)) x.1 y.1 ≠ 0 := by
    intro j x y heq
    rw [hRzero]
    rw [hRcore x] at heq
    exact hD₃pair j x y heq
  have hRnoE : ∀ j (x y z : ClosedD2), x ≠ y → R.core x = R.core y → R.core x ≠ (F j).core z := by
    intro j x y z hne heq
    rw [hRcore x,hRcore y] at heq
    rw [hRcore x]
    exact hD₃noE j x y z hne heq
  have hRZ : Disjoint (range R.core) Z_avoid := by rw [hRCoreRange]; exact hD₃Z
  have hRselfFin := (disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant R hRbij
    (genericCap_self_open C') hRself).1
  have hRpairFin (j : Fin n) := (disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant R hRbij
    (F j) (genericCap_pair_open R (F j) (hRF j) (hFb j)) (hRpair j)).1
  refine ⟨C',hRRange,hRV,fun p => (R.agrees_boundary p).trans (D.disc.agrees_boundary p).symm,
    (hVZ.union_left hbZ).mono_left hRRange,hRZ,hRself,hRselfFin,hRpair,hRpairFin,hRF,hRnoE,?_⟩
  intro j y hy hHit x hEq
  obtain ⟨z,hz⟩ := hHit
  let a : ClosedD2 := ⟨y,hy⟩
  have ha : discCoreMap4D R y = R.core a := R.extMap_eq (a,⟨0,mem_closedBall_self zero_le_one⟩)
  by_contra hne
  have hxa : x ≠ a := fun h => hne (congrArg Subtype.val h)
  exact hRnoE j x a z hxa (hEq.trans ha) (hEq.trans hz.symm)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_relative_genericCap_for_fixedGuides
