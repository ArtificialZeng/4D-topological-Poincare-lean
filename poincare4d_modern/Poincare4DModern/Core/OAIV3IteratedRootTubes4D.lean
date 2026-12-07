import Poincare4DModern.Core.OAIV3StrictRootTube4D

/-! Remove all simple transverse strict-base root-core crossings
by finite iteration of actual V3 tubes. The regularity and all
remaining crossing germs are preserved at every step. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private lemma tube_sign_eq_of_eventuallyEq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {f g h : Euc2 → M} {a p : Euc2}
    (hfg : f =ᶠ[𝓝 a] g) :
    manifoldTransverseSign4D orient f h a p = manifoldTransverseSign4D orient g h a p := by
  unfold manifoldTransverseSign4D
  rw [hfg.eq_of_nhds]
  unfold transverseSign
  have hfd : fderiv ℝ (chartAt Euc4 (g a) ∘ f) a =
      fderiv ℝ (chartAt Euc4 (g a) ∘ g) a :=
    (hfg.fun_comp (chartAt Euc4 (g a))).fderiv_eq
  simp only [transverseDiffMap,hfd]
  rfl

/-- Given finitely many simple transverse crossings in the strict
punctured base (and a dual based at a non-crossing point), tube them
all off the root. The cap's full support remains in the initial cap,
root thickening and dual; it introduces no higher-stage core contacts.
This is a core-level result; avoidance of the entire thickened root
is a subsequent neighborhood-thinning problem. -/
theorem P1BGeometricHandoffV3.exists_remove_allStrictBaseCrossings
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {b_D : FramedDiskBoundary M OG.obstacleW}
    (D : SmoothCap4D b_D)
    (hHits : ∀ u : ClosedD2, D.disc.core u ∈ (G_W k).stage1.toThickened.coreSurface →
      u.1 ∈ OpenD2 ∧ ∃ p ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus,
        discCoreMap4D D.disc u.1 = (G_W k).stage1.baseMap (euc2ProdToEuc4 (p,0)) ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D D.disc)
          (fun t : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (t,0))) u.1 p ≠ 0)
    (hEnd : (G_W k).stage1.baseMap (euc2ProdToEuc4 (Q.hitBase k,0)) ∉ range D.disc.core)
    (hSingle : ∀ u : ClosedD2, D.disc.core u ∈ (G_W k).stage1.toThickened.coreSurface →
      ∀ v : ClosedD2, D.disc.core v = D.disc.core u → v = u)
    (hRootFin : {u : ClosedD2 | D.disc.core u ∈ (G_W k).stage1.toThickened.coreSurface}.Finite)
    (hBroot : Disjoint (range b_D.map) (G_W k).stage1.toThickened.thickening)
    (hBdual : Disjoint (range b_D.map) (range (Q.dual k).framing)) :
    ∃ D' : SmoothCap4D b_D,
      range D'.disc.framing ⊆ range D.disc.framing ∪ (G_W k).stage1.toThickened.thickening ∪
        range (Q.dual k).framing ∧
      Disjoint (range D'.disc.core) (G_W k).stage1.toThickened.coreSurface ∧
      (∀ j, range D'.disc.core ∩ ((G_W k).stage2A j).toThickened.thickening ⊆ range D.disc.core) ∧
      (∀ j, range D'.disc.core ∩ ((G_W k).stage2B j).toThickened.thickening ⊆ range D.disc.core) := by
  classical
  let S := (G_W k).stage1
  let R := S.toThickened.coreSurface
  let T := S.toThickened.thickening
  let H := range (Q.dual k).framing
  let Cross (C : SmoothCap4D b_D) : Set M := range C.disc.core ∩ R
  let Par (C : SmoothCap4D b_D) : Set ClosedD2 := {u | C.disc.core u ∈ R}
  let q := S.baseMap (euc2ProdToEuc4 (Q.hitBase k,0))
  have hq : q ∈ R := by
    have hstrict : Q.hitBase k ∈ strictRootPuncturedBase S.toThickened.genus := by
      refine ⟨?_,fun j => ?_⟩
      · linarith [Q.hit_room k,Q.patchRadius_pos k]
      · linarith [Q.hit_avoids_punctures k j,Q.patchRadius_pos k]
    exact ((G_W k).strictBase_core_and_higher hstrict
      ⟨0,mem_closedBall_self zero_le_one⟩).2.1.mpr rfl
  have hFcross (C : SmoothCap4D b_D) (hF : (Par C).Finite) : (Cross C).Finite := by
    apply (hF.image C.disc.core).subset
    rintro _ ⟨⟨u,rfl⟩,hu⟩
    exact ⟨u,hu,rfl⟩
  have hind (n : ℕ) : ∀ C : SmoothCap4D b_D,
      (Cross C).ncard = n →
      range C.disc.framing ⊆ range D.disc.framing ∪ T ∪ H →
      (∀ j, range C.disc.core ∩ ((G_W k).stage2A j).toThickened.thickening ⊆ range D.disc.core) →
      (∀ j, range C.disc.core ∩ ((G_W k).stage2B j).toThickened.thickening ⊆ range D.disc.core) →
      (∀ u : ClosedD2, C.disc.core u ∈ R →
        C.disc.core u = D.disc.core u ∧
        u.1 ∈ OpenD2 ∧ discCoreMap4D C.disc =ᶠ[𝓝 u.1] discCoreMap4D D.disc) →
      ∃ C' : SmoothCap4D b_D,
        range C'.disc.framing ⊆ range D.disc.framing ∪ T ∪ H ∧
        Disjoint (range C'.disc.core) R ∧
        (∀ j, range C'.disc.core ∩ ((G_W k).stage2A j).toThickened.thickening ⊆ range D.disc.core) ∧
        (∀ j, range C'.disc.core ∩ ((G_W k).stage2B j).toThickened.thickening ⊆ range D.disc.core) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro C hn hFr hA hB hRet
      have hPar : (Par C).Finite := hRootFin.subset fun u hu => (show D.disc.core u ∈ R from (hRet u hu).1 ▸ hu)
      by_cases he : Cross C = ∅
      · exact ⟨C,hFr,Set.disjoint_iff_inter_eq_empty.mpr he,hA,hB⟩
      · obtain ⟨x,⟨⟨u,rfl⟩,hu⟩⟩ := nonempty_iff_ne_empty.mpr he
        obtain ⟨hcu,hui,hgerm⟩ := hRet u hu
        have huD : D.disc.core u ∈ R := hcu ▸ hu
        obtain ⟨_,p,hp,hDp,hTr⟩ := hHits u huD
        have hCp : discCoreMap4D C.disc u.1 = S.baseMap (euc2ProdToEuc4 (p,0)) :=
          hgerm.eq_of_nhds.trans hDp
        have hCTr : manifoldTransverseSign4D P.orient (discCoreMap4D C.disc)
            (fun t : Euc2 => S.baseMap (euc2ProdToEuc4 (t,0))) u.1 p ≠ 0 := by
          rw [tube_sign_eq_of_eventuallyEq P.orient hgerm]
          exact hTr
        have hCend : q ∉ range C.disc.core := by
          rintro ⟨v,hv⟩
          have hvR : C.disc.core v ∈ R := hv.symm ▸ hq
          exact hEnd ⟨v,(hRet v hvR).1.symm.trans hv⟩
        have hCsingle : ∀ v : ClosedD2, C.disc.core v = discCoreMap4D C.disc u.1 → v.1 = u.1 := by
          intro v hv
          rw [discCoreMap4D_eq_core C.disc u] at hv
          have hvR : C.disc.core v ∈ R := hv.symm ▸ hu
          exact congrArg Subtype.val (hSingle u huD v ((hRet v hvR).1.symm.trans (hv.trans hcu)))
        obtain ⟨C₂,hFr₂,hEq₂,hA₂,hB₂,hgerm₂⟩ :=
          Q.exists_tube_strictBaseCrossing k C hui hp hCp hCTr hCend hCsingle hPar hBroot hBdual
        have hEq : Cross C₂ = Cross C \ {C.disc.core u} := by
          change range C₂.disc.core ∩ R = _
          rw [hEq₂,discCoreMap4D_eq_core C.disc u]
        have hlt : (Cross C₂).ncard < n := by
          rw [hEq,← hn]
          exact ncard_sdiff_singleton_lt_of_mem ⟨⟨u,rfl⟩,hu⟩ (hFcross C hPar)
        apply ih _ hlt C₂ rfl
        · exact hFr₂.trans (union_subset (union_subset hFr
            (subset_union_right.trans subset_union_left)) subset_union_right)
        · intro j x hx
          exact hA j ⟨hA₂ j hx,hx.2⟩
        · intro j x hx
          exact hB j ⟨hB₂ j hx,hx.2⟩
        · intro v hv
          obtain ⟨he,hg⟩ := hgerm₂ v hv
          obtain ⟨he',hi,hg'⟩ := hRet v (he ▸ hv)
          exact ⟨he.trans he',hi,(hg hi).trans hg'⟩
  apply hind _ D rfl (subset_union_left.trans subset_union_left)
    (fun _ => inter_subset_left) (fun _ => inter_subset_left)
  intro u hu
  exact ⟨rfl,(hHits u hu).1,EventuallyEq.rfl⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.exists_remove_allStrictBaseCrossings
