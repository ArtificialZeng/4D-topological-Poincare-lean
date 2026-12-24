import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18RelativeCapArcPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Iterate the actual relative core push-down through the target's
finite allowed arcs. Protect other target cores even when the fixed
target meets them at finitely many points. Exact intersection sets
with every protected subset are retained. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem SmoothCap4D.exists_pushDown_allSimpleCoreCrossings_avoiding_finite
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K_D K_C : Set M} {b_D : FramedDiskBoundary M K_D} {b_C : FramedDiskBoundary M K_C}
    (D : SmoothCap4D b_D) (C : SmoothCap4D b_C)
    (V Z N : Set M) (hVo : IsOpen V) (hVN : V ⊆ N) (hVZ : Disjoint V Z)
    (B : Set Euc2) (hB : B.Finite)
    (hD_V : ∀ u ∈ ClosedD2, u ∉ B → D.zeroSheetPush u ∈ V)
    (hCN : range C.disc.framing ⊆ N)
    (hCrossBad : ∀ u ∈ ClosedD2, D.zeroSheetPush u ∈ range C.disc.core → u ∉ B)
    (u_end : Euc2) (huend1 : ‖u_end‖ = 1) (huendB : u_end ∉ B)
    (hNK : Disjoint N K_C) (hBZ : range b_C.map ⊆ Z)
    (hBd : ∀ u ∈ BoundaryS1, D.zeroSheetPush u ∉ range C.disc.core)
    (hSingle : ∀ u ∈ ClosedD2, D.zeroSheetPush u ∈ range C.disc.core →
      ∀ v ∈ ClosedD2, D.zeroSheetPush u = D.zeroSheetPush v → v = u)
    (hSelfFin : {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      D.zeroSheetPush u = D.zeroSheetPush v}.Finite)
    (hCrossFin : {u : Euc2 | u ∈ ClosedD2 ∧ D.zeroSheetPush u ∈ range C.disc.core}.Finite) :
    ∃ (C' : SmoothCap4D b_C) (Φ : SmoothDiffeo4D M),
      (∀ x ∉ V, Φ x = x) ∧ (∀ x ∈ Z, Φ x = x) ∧ MapsTo Φ N N ∧
      (∀ p : attachingRegion, C'.disc.framing p.1 = C.disc.framing p.1) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧ range C'.disc.framing ⊆ N ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      Disjoint (range C'.disc.core) (range D.disc.core) ∧
      (∀ T ⊆ Z, range C'.disc.core ∩ T = range C.disc.core ∩ T) := by
  classical
  let T := range D.disc.core
  let Cross (C₁ : SmoothCap4D b_C) : Set M := range C₁.disc.core ∩ T
  let Par (C₁ : SmoothCap4D b_C) : Set Euc2 :=
    {u | u ∈ ClosedD2 ∧ D.zeroSheetPush u ∈ range C₁.disc.core}
  have hParC : (Par C).Finite := hCrossFin
  have hCrossC : (Cross C).Finite := by
    apply (hParC.image D.zeroSheetPush).subset
    rintro x ⟨hx,⟨u,rfl⟩⟩
    refine ⟨u.1,⟨u.2,?_⟩,D.zeroSheetPush_eq_core u⟩
    rw [D.zeroSheetPush_eq_core]
    exact hx
  have hpar_subset {C₁ C₂ : SmoothCap4D b_C} (h : Cross C₁ ⊆ Cross C₂) : Par C₁ ⊆ Par C₂ := by
    intro u hu
    have hT : D.zeroSheetPush u ∈ T :=
      ⟨⟨u,hu.1⟩,(D.zeroSheetPush_eq_core ⟨u,hu.1⟩).symm⟩
    exact ⟨hu.1,(h ⟨hu.2,hT⟩).1⟩
  have hind (n : ℕ) :
      ∀ (C₁ : SmoothCap4D b_C), range C₁.disc.framing ⊆ N →
        Cross C₁ ⊆ Cross C → (Cross C₁).ncard = n →
      ∃ (C' : SmoothCap4D b_C) (Φ : SmoothDiffeo4D M),
        (∀ x ∉ V, Φ x = x) ∧ (∀ x ∈ Z, Φ x = x) ∧ MapsTo Φ N N ∧
        range C'.disc.framing = Φ '' range C₁.disc.framing ∧ range C'.disc.framing ⊆ N ∧
        range C'.disc.core = Φ '' range C₁.disc.core ∧
        Disjoint (range C'.disc.core) T := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro C₁ hC₁N hCross hn
      have hF : (Cross C₁).Finite := hCrossC.subset hCross
      by_cases hE : Cross C₁ = ∅
      · have hDisj : Disjoint (range C₁.disc.core) T := Set.disjoint_iff_inter_eq_empty.mpr hE
        exact ⟨C₁,SmoothDiffeo4D.refl M,fun _ _ => rfl,fun _ _ => rfl,
          fun _ hx => hx,by simp [SmoothDiffeo4D.refl],hC₁N,
          by simp [SmoothDiffeo4D.refl],hDisj⟩
      · obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr hE
        obtain ⟨u,hu⟩ := hx.2
        let a : Euc2 := u.1
        have hT : D.zeroSheetPush a = x := (D.zeroSheetPush_eq_core u).trans hu
        have hA : D.zeroSheetPush a ∈ range C₁.disc.core := hT.symm ▸ hx.1
        have hxOld := hCross hx
        have hAold : D.zeroSheetPush a ∈ range C.disc.core := hT.symm ▸ hxOld.1
        have ha1 : ‖a‖ < 1 := by
          by_contra h
          have ha := le_antisymm (norm_le_one_of_closedD2 u) (le_of_not_gt h)
          exact hBd a (mem_sphere_zero_iff_norm.mpr ha) hAold
        have hEnd : D.zeroSheetPush u_end ∉ range C₁.disc.core := by
          intro h
          have hTend : D.zeroSheetPush u_end ∈ T :=
            ⟨⟨u_end,mem_closedBall_zero_iff.mpr huend1.le⟩,(D.zeroSheetPush_eq_core ⟨u_end,mem_closedBall_zero_iff.mpr huend1.le⟩).symm⟩
          exact hBd u_end (mem_sphere_zero_iff_norm.mpr huend1) (hCross ⟨h,hTend⟩).1
        obtain ⟨C₂,Φ,u_exit,_,_,_,hΦfix,hΦZ,hΦN,_,hFr,hC₂N,hCo,_,hEq⟩ :=
          D.exists_pushDown_smoothCap_coreCrossing_avoiding_finite C₁ V Z N hVo hVN hVZ B hB hD_V hC₁N
            hNK hBZ a u_end ha1 huend1 (hCrossBad a u.2 hAold) huendB hA hEnd (hSingle a u.2 hAold)
            hSelfFin (hParC.subset (hpar_subset hCross))
        have hEq' : Cross C₂ = Cross C₁ \ {x} := by
          change range C₂.disc.core ∩ T = _
          rw [hEq,hT]
        have hC₂Cross : Cross C₂ ⊆ Cross C := by
          rw [hEq']
          exact sdiff_subset.trans hCross
        have hlt : (Cross C₂).ncard < n := by
          rw [hEq',← hn]
          exact ncard_sdiff_singleton_lt_of_mem hx hF
        obtain ⟨C',Ψ,hΨfix,hΨZ,hΨN,hΨFr,hC'N,hΨCo,hD'⟩ :=
          ih _ hlt C₂ hC₂N hC₂Cross rfl
        refine ⟨C',Φ.trans Ψ,?_,?_,?_,?_,hC'N,?_,hD'⟩
        · intro y hy
          change Ψ (Φ y) = y
          rw [hΦfix y hy,hΨfix y hy]
        · intro y hy
          change Ψ (Φ y) = y
          rw [hΦZ y hy,hΨZ y hy]
        · exact fun y hy => hΨN (hΦN hy)
        · change range C'.disc.framing = (Ψ ∘ Φ) '' range C₁.disc.framing
          rw [hΨFr,hFr,image_comp]
        · change range C'.disc.core = (Ψ ∘ Φ) '' range C₁.disc.core
          rw [hΨCo,hCo,image_comp]
  obtain ⟨C',Φ,hfix,hZ,hN,hFr,hFrN,hCo,hDisj⟩ := hind _ C hCN Subset.rfl rfl
  refine ⟨C',Φ,hfix,hZ,hN,fun p => (C'.disc.agrees_boundary p).trans (C.disc.agrees_boundary p).symm,
    hFr,hFrN,hCo,hDisj,?_⟩
  intro T hTZ
  rw [hCo]
  ext x
  constructor
  · rintro ⟨⟨y,hy,he⟩,hx⟩
    have hyx : y = x := Φ.toHomeomorph.injective (he.trans (hZ x (hTZ hx)).symm)
    exact ⟨hyx ▸ hy,hx⟩
  · rintro ⟨hx,hTx⟩
    exact ⟨⟨x,hx,hZ x (hTZ hTx)⟩,hTx⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothCap4D.exists_pushDown_allSimpleCoreCrossings_avoiding_finite
