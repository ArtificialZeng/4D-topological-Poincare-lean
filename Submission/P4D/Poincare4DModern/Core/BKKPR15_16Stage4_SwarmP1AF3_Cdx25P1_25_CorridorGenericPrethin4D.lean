import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_20_HighBandFramingClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Reserve a closed corridor in the kept-base part of the construction
by thinning the generic family *before* selecting the wide plan. All
core maps and puncture selections are preserved exactly. The possible
increase in the collar threshold is kept explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

private abbrev cdx25p1GenericFamilyType (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) :=
  Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)

/-- Simultaneous normal thinning of every generic cap off a closed
corridor missing the common core/seam union. The output is still a
literal generic family for the same initial caps and the same open
and core obstacle sets. -/
theorem cdx25p1_prethin_generic_reserve_corridor
    (Z : Set M) (hZ : IsClosed Z)
    (hCore : Disjoint Z (cdxUltra25_genericCoreSeamUnion G)) :
    ∃ G' : cdx25p1GenericFamilyType sep,
      (∀ x, G.r_col x ≤ G'.r_col x) ∧
      (∀ x, (G'.C x).disc.core = (G.C x).disc.core) ∧
      (∀ x, discCoreMap4D (G'.C x).disc = discCoreMap4D (G.C x).disc) ∧
      (∀ x, Set.range (G'.C x).disc.framing ⊆ Set.range (G.C x).disc.framing) ∧
      Disjoint Z (⋃ x, Set.range (G'.C x).disc.framing) := by
  classical
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  have hh (x : I) :
      ∃ C : SmoothCap4D (s2bParBdry x), ∃ a : ℝ,
        G.r_col x ≤ a ∧ a < 1 ∧
        C.disc.core = (G.C x).disc.core ∧
        discCoreMap4D C.disc = discCoreMap4D (G.C x).disc ∧
        Set.range C.disc.framing ⊆ Set.range (G.C x).disc.framing ∧
        (∀ p : StandardHandle, a ≤ ‖(p.1 : Euc 2)‖ →
          C.disc.framing p = (G.C x).disc.framing p) ∧
        Disjoint (Set.range C.disc.framing) Z := by
    have hC0 : Disjoint ((G.C x).disc.core '' (Set.univ : Set ClosedD2)) Z :=
      hCore.symm.mono_left fun _ h => mem_iUnion.mpr ⟨x,Or.inl (Set.image_subset_range _ _ h)⟩
    have hBdy : Disjoint (Set.range (s2bParBdry x).map) Z :=
      hCore.symm.mono_left fun _ h => mem_iUnion.mpr ⟨x,Or.inr h⟩
    obtain ⟨a,ρ,ha,ha1,hρ,hρ1,hThin⟩ :=
      s2b_exists_thinNormal_disj_closed (G.C x) isClosed_univ hZ hC0 hBdy
    have ha0 : 0 < a := by linarith
    let C := (G.C x).thinNormal hρ hρ1 ha0 ha1
    let t := max (G.r_col x) ((1+a)/2)
    have ht := le_max_left (G.r_col x) ((1+a)/2)
    refine ⟨C,t,ht,max_lt (G.hr_col x).2 (by linarith),
      ContinuousMap.ext ((G.C x).thinNormal_core_eq hρ hρ1 ha0 ha1), ?_,
      (G.C x).thinNormal_range_subset hρ hρ1 ha0 ha1,?_,?_⟩
    · funext u
      change (G.C x).disc.extMap (thinNormalMap4D ρ a (euc2ProdToEuc4 (u,0))) = _
      rw [thinNormalMap4D_core]
      rfl
    · intro p hp
      rw [← C.disc.extMap_eq, ← (G.C x).disc.extMap_eq]
      change (G.C x).disc.extMap (thinNormalMap4D ρ a (handleToEuc4 p)) = _
      rw [thinNormalMap4D_eq_id_of_ge ha1]
      have hle : (1+a)/2 ≤ ‖(p.1 : Euc 2)‖ := (le_max_right _ _).trans hp
      change (1+a)/2 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖
      simpa [handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] using hle
    · rw [Set.disjoint_left]
      rintro _ ⟨p,rfl⟩ hZp
      exact Set.disjoint_left.mp (hThin hρ hρ1 ha0 ha1 le_rfl le_rfl) ⟨p,trivial,rfl⟩ hZp
  choose C t ht ht1 hcore hmap hsub hcol hdisj using hh
  let G' : cdx25p1GenericFamilyType sep := {
    C := C
    r_col := t
    hr_col := fun x => ⟨(G.hr_col x).1.trans (ht x),ht1 x⟩
    sub := fun x => (hsub x).trans (G.sub x)
    collar := fun x p hp => (hcol x p hp).trans (G.collar x p ((ht x).trans hp))
    open_disj := by intro x u hu; rw [hcore]; exact G.open_disj x u hu
    core_disj := fun x => by rw [hcore]; exact G.core_disj x
    self_tr := by
      intro x u v hne h
      rw [hcore] at h
      rw [hmap]
      exact G.self_tr x u v hne h
    pair_tr := by
      intro x y hne u v h
      rw [hcore,hcore] at h
      rw [hmap,hmap]
      exact G.pair_tr x y hne u v h
    no_triple := by
      intro x y z u v w hxy hxz hyz he
      rw [hcore,hcore] at he
      rw [hcore,hcore]
      exact G.no_triple x y z u v w hxy hxz hyz he
    self_fin := by intro x; simp only [hcore]; exact G.self_fin x
    pair_fin := by intro x y hxy; simp only [hcore]; exact G.pair_fin x y hxy
    hit_lt_rcol_self := by
      intro x u v hne h
      rw [hcore] at h
      exact ⟨(G.hit_lt_rcol_self x u v hne h).1.trans_le (ht x),
        (G.hit_lt_rcol_self x u v hne h).2.trans_le (ht x)⟩
    hit_lt_rcol_pair := by
      intro x y hne u v h
      rw [hcore,hcore] at h
      exact ⟨(G.hit_lt_rcol_pair x y hne u v h).1.trans_le (ht x),
        (G.hit_lt_rcol_pair x y hne u v h).2.trans_le (ht y)⟩
    lf := G.lf.subset hsub
    enum := G.enum
    enum_inj := G.enum_inj }
  exact ⟨G',ht,hcore,hmap,hsub,disjoint_iUnion_right.mpr fun x => (hdisj x).symm⟩

/-- Preserve the exact finite puncture sets and partner assignment
after normal thinning, not merely the existence of a new selection. -/
def cdx25p1_transport_selection_coreEq
    {G' : cdx25p1GenericFamilyType sep}
    (Sel : Extra05EPunctureSelection G)
    (hr : ∀ x, G.r_col x ≤ G'.r_col x)
    (hc : ∀ x, (G'.C x).disc.core = (G.C x).disc.core)
    (hm : ∀ x, discCoreMap4D (G'.C x).disc = discCoreMap4D (G.C x).disc) :
    Extra05EPunctureSelection G' where
  P := Sel.P
  P_lt_rcol := fun x u hu => (Sel.P_lt_rcol x u hu).trans_le (hr x)
  partner := Sel.partner
  partner_hit := fun x u => by rw [hc,hc]; exact Sel.partner_hit x u
  partner_ne := Sel.partner_ne
  partner_not_P := Sel.partner_not_P
  partner_lt_rcol := fun x u => (Sel.partner_lt_rcol x u).trans_le (hr (Sel.partner x u).1)
  partner_transv := fun x u => by rw [hm,hm]; exact Sel.partner_transv x u
  partner_unique := by
    intro x u z w h
    rw [hc,hc] at h
    exact Sel.partner_unique x u z w h
  self_inj_off_P := by
    intro x u v hu hv hne
    rw [hc]
    exact Sel.self_inj_off_P x u v hu hv hne
  pair_disj_off_P := by
    intro x y hne u v hu hv
    rw [hc,hc]
    exact Sel.pair_disj_off_P x y hne u v hu hv
  partner_set_fin := Sel.partner_set_fin

#print axioms cdx25p1_prethin_generic_reserve_corridor
#print axioms cdx25p1_transport_selection_coreEq
end Poincare4DModern.Core
