import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SequentialPendingCancellation4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PendingProtectedRebase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3FiniteWhitneyHits4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3MovingSphereGGBookkeeping4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Actual reachable-state geometry of the selected pending Whitney family

The fixed neighborhoods protect both old and current sources. Stationary
F edits never meet a foreign pending W; the moving G edit may cross such
a W, but the actual local exterior patches ensure transversality and no
new sheet/Whitney triples. At each pending W, compactness gives finite
current strict-interior hits, even though the open lens itself is not
compact.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δW δ' : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  {D : Stage3MixedWhitneyArcs S}
  (T : Stage3SelectedMixedWhitneyFamily D δW)

/-- These are properties of the actual current framed maps. The carrier
envelope and protected neighborhoods are fixed before the first move.
The W family in the predicates is precisely the chosen initial one. -/
structure Stage3PendingGeometry (N : D.κ → Set M)
    (V : Stage2BalancedDETData P δ') (L : Set D.κ) : Prop where
  carrier : ∀ i, Stage3InitialCarrier V i ⊆
    stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier i
  diag : ∀ i, (V.diag_dual_pt i).1 = (S.diag_dual_pt i).1
  guide : D.ProtectedCoreAgreement V L N
  F_hit_agrees : ∀ k ∈ L, ∀ i (x : ClosedD2),
    (S.F₁ i).core x ∈ (T.framed k).wCore '' parabLens2D ∨
      (V.F₁ i).core x ∈ (T.framed k).wCore '' parabLens2D →
    (V.F₁ i).core x = (S.F₁ i).core x
  F_transv : ∀ k ∈ L, ∀ p ∈ parabLensInt2D, ∀ i (x : ClosedD2),
    IsManifoldTransverseAt 4 (T.framed k).wCore (discCoreMap4D (V.F₁ i)) p x.1
  G_transv : ∀ k ∈ L, ∀ p ∈ parabLensInt2D, ∀ i (u : SphereS2),
    IsManifoldTransverseAt 4 (T.framed k).wCore
      (sphereLocalCoreMap4D (V.G₁ i) u) p (sphereLocalCoord4D u)
  no_sheet_double : ∀ k ∈ L, ∀ p ∈ parabLensInt2D, ∀ a b : SheetDom ι, a ≠ b →
    sheetCore V.F₁ V.G₁ a = sheetCore V.F₁ V.G₁ b →
    (T.framed k).wCore p ≠ sheetCore V.F₁ V.G₁ a
  no_foreign_sheet_hit : ∀ k ∈ L, ∀ l ∈ L, k ≠ l →
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, (T.framed k).wCore p = (T.framed l).wCore q →
    ∀ a : SheetDom ι, (T.framed k).wCore p ≠ sheetCore V.F₁ V.G₁ a

/-- Initial reachable geometry, with enlargement of the control radius
only. All maps and source flags are unchanged by the enlargement. -/
theorem Stage3PendingGeometry.initial (N : D.κ → Set M)
    (hscale : ∀ t, δ t ≤ δ' t)
    (hWhole : T.actualWholeGenericity)
    (hClear : ∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      (T.framed k).wCore p = (T.framed l).wCore q →
      ∀ a : SheetDom ι, (T.framed k).wCore p ≠ sheetCore S.F₁ S.G₁ a) :
    Stage3PendingGeometry T N (S.weakenForCasson hscale) Set.univ := by
  refine {
    carrier := fun i => Set.subset_union_left
    diag := fun i => rfl
    guide := fun k hk => ⟨fun i x hx => rfl,fun i u hu => rfl⟩
    F_hit_agrees := fun k hk i x hx => rfl
    F_transv := fun k hk p hp => hWhole.1 k p hp
    G_transv := fun k hk p hp => hWhole.2.1 k p hp
    no_sheet_double := fun k hk p hp => hWhole.2.2.1 k p hp
    no_foreign_sheet_hit := fun k hk l hl => hClear k l }

/-- A current stationary F branch at a pending W has original
carrier incidence. The later push can therefore use precisely this W
carrier without any growth of the global envelope. -/
theorem Stage3PendingGeometry.F_hit_has_original_incidence
    {N : D.κ → Set M} {V : Stage2BalancedDETData P δ'} {L : Set D.κ}
    (R : Stage3PendingGeometry T N V L)
    {k : D.κ} (hk : k ∈ L) {p : Euc 2} (hp : p ∈ parabLens2D)
    (i : ι) (x : ClosedD2) (he : (V.F₁ i).core x = (T.framed k).wCore p) :
    T.carrier k ⊆ stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier i := by
  have hx : (V.F₁ i).core x ∈ (T.framed k).wCore '' parabLens2D := ⟨p,hp,he.symm⟩
  have hOld := R.F_hit_agrees k hk i x (Or.inr hx)
  have hC : (T.framed k).wCore p ∈ T.carrier k := by
    apply T.coreCarrier_sub k
    exact ⟨WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0],⟨rfl,rfl,hp⟩,rfl⟩
  have hInc : k ∈ stage3WhitneyIncidence (Stage3InitialCarrier S) T.carrier i := by
    refine ⟨(T.framed k).wCore p,Or.inl ((S.F₁ i).range_core_subset ⟨x,?_⟩),hC⟩
    exact hOld.symm.trans he
  intro y hy
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨k,hInc,hy⟩)

/-- Finiteness of current strict-interior sheet hits at a pending W.
The preimage of the protected open guide neighborhood contains the
entire Whitney boundary. On it the current tags are the original tags;
the remainder of the closed lens is compact and strictly interior. -/
theorem Stage3PendingGeometry.finite_current_strict_hits
    {N : D.κ → Set M} {V : Stage2BalancedDETData P δ'} {L : Set D.κ}
    (R : Stage3PendingGeometry T N V L)
    (hGuide : ∀ k, D.image k ⊆ interior (N k))
    (hOld : ∀ k, {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      (T.framed k).wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite)
    {k : D.κ} (hk : k ∈ L) :
    {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      (T.framed k).wCore pa.1 = sheetCore V.F₁ V.G₁ pa.2}.Finite := by
  obtain ⟨U,hU,hLU,hsm⟩ := (T.framed k).exists_open_smooth_core
  let O := U ∩ (T.framed k).wCore ⁻¹' interior (N k)
  have hO : IsOpen O := hsm.continuousOn.isOpen_inter_preimage hU isOpen_interior
  let C := parabLens2D \ O
  have hCc : IsCompact C := isCompact_parabLens2D.diff hO
  have hCint : C ⊆ parabLensInt2D := by
    intro p hp
    by_contra hn
    exact hp.2 ⟨hLU hp.1,hGuide _ (T.boundary_core_in_guide k p hp.1 hn)⟩
  have hFin : {pa : Euc 2 × SheetDom ι | pa.1 ∈ C ∧
      (T.framed k).wCore pa.1 = sheetCore V.F₁ V.G₁ pa.2}.Finite :=
    stage3_finite_actual_core_hits_on_compact V hCc hU
      (fun _ hp => hLU hp.1) hsm
      (fun p hp => R.F_transv k hk p (hCint hp))
      (fun p hp => R.G_transv k hk p (hCint hp))
  refine ((hOld k).union hFin).subset ?_
  intro pa hp
  by_cases hN : (T.framed k).wCore pa.1 ∈ interior (N k)
  · left
    refine ⟨hp.1,?_⟩
    have hEq : sheetCore V.F₁ V.G₁ pa.2 = sheetCore S.F₁ S.G₁ pa.2 := by
      rcases pa with ⟨p,a⟩
      rcases a with ⟨i,x⟩|⟨j,u⟩
      · have he : (T.framed k).wCore p = (V.F₁ i).core x := hp.2
        exact (R.guide k hk).1 i x (Or.inr (interior_subset (he ▸ hN)))
      · have he : (T.framed k).wCore p = (V.G₁ j).core u := hp.2
        exact (R.guide k hk).2 j u (Or.inr (interior_subset (he ▸ hN)))
    exact hp.2.trans hEq
  · right
    exact ⟨⟨⟨hp.1.1.le,hp.1.2.1.le,hp.1.2.2.le⟩,fun h => hN h.2⟩,hp.2⟩


/-- The original Whitney discs avoid the attaching-region family, so
every actual disc source at any pending Whitney hit is interior. -/
theorem Stage3SelectedMixedWhitneyFamily.disc_source_interior_at_W
    (V : Stage2BalancedDETData P δ') (k : D.κ)
    {p : Euc 2} (hp : p ∈ parabLens2D) (i : ι) (x : ClosedD2)
    (he : (T.framed k).wCore p = (V.F₁ i).core x) :
    x.1 ∈ OpenD2 := by
  by_contra hn
  have hx : ‖x.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2)
    (le_of_not_gt (fun h => hn (mem_ball_zero_iff.mpr h)))
  let z : BoundaryS1 := ⟨x.1,mem_sphere_zero_iff_norm.mpr hx⟩
  have heq : boundaryS1ToD2 z = x := Subtype.ext rfl
  have hb : (V.F₁ i).core x ∈ Set.range (P.boundary i).map := by
    rw [← heq,(V.F₁ i).core_agrees_boundary z]
    exact ⟨_,rfl⟩
  have hw : (T.framed k).wCore p ∈
      (T.framed k).Ψ_W '' Metric.thickening (T.framed k).r_W parabLens4D :=
    ⟨WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0],
      Metric.self_subset_thickening (T.framed k).hrW_pos _ ⟨rfl,rfl,hp⟩,rfl⟩
  exact Set.disjoint_left.mp (T.framed k).disj_K hw
    (Or.inr (Set.mem_iUnion.mpr ⟨i,he ▸ hb⟩))

/-- Actual reachable-state preservation. The stationary disc clearance
support is disjoint from every still-pending W. A moving sphere may
meet foreign pending W's but all new local hits must satisfy the
three explicit geometric clauses, which are the actual external-patch
consequences of the local move. Outside the supports the old properties
and all old derivatives are unchanged. -/
theorem Stage3PendingGeometry.of_supported_edits
    {N : D.κ → Set M} {V V' : Stage2BalancedDETData P δ'} {L L' : Set D.κ}
    (R : Stage3PendingGeometry T N V L)
    (hLL : L' ⊆ L) {UF UG : Set M} (hUF : IsClosed UF) (hUG : IsClosed UG)
    (hF : ∀ i, CoreEditSupported (V.F₁ i).core (V'.F₁ i).core UF)
    (hG : ∀ i, CoreEditSupported (V.G₁ i).core (V'.G₁ i).core UG)
    (hGuide : ∀ k ∈ L', Disjoint (UF ∪ UG) (N k))
    (hFforeign : ∀ k ∈ L', Disjoint UF ((T.framed k).wCore '' parabLens2D))
    (hCarrier : ∀ i, Stage3InitialCarrier V' i ⊆
      stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier i)
    (hDiag : ∀ i, (V'.diag_dual_pt i).1 = (V.diag_dual_pt i).1)
    (hLocalG : ∀ k ∈ L', ∀ p ∈ parabLensInt2D,
      (T.framed k).wCore p ∈ UG → ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 (T.framed k).wCore
        (sphereLocalCoreMap4D (V'.G₁ i) u) p (sphereLocalCoord4D u))
    (hLocalDouble : ∀ k ∈ L', ∀ p ∈ parabLensInt2D,
      (T.framed k).wCore p ∈ UG → ∀ a b : SheetDom ι, a ≠ b →
      sheetCore V'.F₁ V'.G₁ a = sheetCore V'.F₁ V'.G₁ b →
      (T.framed k).wCore p ≠ sheetCore V'.F₁ V'.G₁ a)
    (hLocalForeign : ∀ k ∈ L', ∀ l ∈ L', k ≠ l →
      ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      (T.framed k).wCore p ∈ UG →
      (T.framed k).wCore p = (T.framed l).wCore q →
      ∀ a : SheetDom ι, (T.framed k).wCore p ≠ sheetCore V'.F₁ V'.G₁ a) :
    Stage3PendingGeometry T N V' L' := by
  have hOutF (k : D.κ) (hk : k ∈ L') (p : Euc 2) (hp : p ∈ parabLens2D) :
      (T.framed k).wCore p ∉ UF :=
    fun h => Set.disjoint_left.mp (hFforeign k hk) h ⟨p,hp,rfl⟩
  have hAtF (k : D.κ) (hk : k ∈ L') (p : Euc 2) (hp : p ∈ parabLens2D)
      (i : ι) (x : ClosedD2) (he : (T.framed k).wCore p = (V'.F₁ i).core x) :
      (V'.F₁ i).core x = (V.F₁ i).core x :=
    (hF i).eq_of_new_outside (he ▸ hOutF k hk p hp)
  have hAtOutside (k : D.κ) (hk : k ∈ L') (p : Euc 2) (hp : p ∈ parabLens2D)
      (hOut : (T.framed k).wCore p ∉ UG) (a : SheetDom ι)
      (he : (T.framed k).wCore p = sheetCore V'.F₁ V'.G₁ a) :
      sheetCore V'.F₁ V'.G₁ a = sheetCore V.F₁ V.G₁ a := by
    rcases a with ⟨i,x⟩|⟨i,u⟩
    · exact hAtF k hk p hp i x he
    · change (T.framed k).wCore p = (V'.G₁ i).core u at he
      exact (hG i).eq_of_new_outside (he ▸ hOut)
  refine {
    carrier := hCarrier
    diag := fun i => (hDiag i).trans (R.diag i)
    guide := D.protectedCoreAgreement_of_supported_edit R.guide hLL hGuide
      (fun i x => (hF i x).imp id (fun h => ⟨Or.inl h.1,Or.inl h.2⟩))
      (fun i u => (hG i u).imp id (fun h => ⟨Or.inr h.1,Or.inr h.2⟩))
    F_hit_agrees := ?_
    F_transv := ?_
    G_transv := ?_
    no_sheet_double := ?_
    no_foreign_sheet_hit := ?_ }
  · intro k hk i x hx
    rcases hx with hOld|hNew
    · have he := R.F_hit_agrees k (hLL hk) i x (Or.inl hOld)
      have hNo : (V.F₁ i).core x ∉ UF :=
        fun h => Set.disjoint_left.mp (hFforeign k hk) h (he.symm ▸ hOld)
      exact ((hF i).eq_of_old_outside hNo).trans he
    · have hNo : (V'.F₁ i).core x ∉ UF :=
        fun h => Set.disjoint_left.mp (hFforeign k hk) h hNew
      have he := (hF i).eq_of_new_outside hNo
      exact he.trans (R.F_hit_agrees k (hLL hk) i x (Or.inr (he ▸ hNew)))
  · intro k hk p hp i x hEq
    have hpL : p ∈ parabLens2D := ⟨hp.1.le,hp.2.1.le,hp.2.2.le⟩
    have he : (T.framed k).wCore p = (V'.F₁ i).core x :=
      hEq.trans (discCoreMap4D_eq_core _ _)
    have hSame := hAtF k hk p hpL i x he
    have hOld : (T.framed k).wCore p = (V.F₁ i).core x := he.trans hSame
    have hx := T.disc_source_interior_at_W V k hpL i x hOld
    have hgerm := CInfFramedDisc.core_germ_eq_of_supported hUF (hF i) hx
      (hOld ▸ hOutF k hk p hpL)
    have hOldEq : (T.framed k).wCore p = discCoreMap4D (V.F₁ i) x.1 :=
      hOld.trans (discCoreMap4D_eq_core _ _).symm
    have hsg := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hOldEq).mpr
      (R.F_transv k (hLL hk) p hp i x)
    have hg := p1a_transverseSign_congr_nhds P.orient (α := (T.framed k).wCore) (x := p) EventuallyEq.rfl hgerm
    exact ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
      (fun h => hsg (hg.symm.trans h))) hEq
  · intro k hk p hp i u
    by_cases hIn : (T.framed k).wCore p ∈ UG
    · exact hLocalG k hk p hp hIn i u
    · intro hEq
      have he : (T.framed k).wCore p = (V'.G₁ i).core u :=
        hEq.trans (p1a_sphere_local_core_at _ _)
      have hSame := (hG i).eq_of_new_outside (he ▸ hIn)
      have hOld : (T.framed k).wCore p = (V.G₁ i).core u := he.trans hSame
      have hOut : (V.G₁ i).core u ∈ interior UGᶜ := by
        rw [hUG.isOpen_compl.interior_eq]
        exact hOld ▸ hIn
      have hgerm := stage3_sphereLocalCoreMap_eventuallyEq_of_protected
        (V.G₁ i) (V'.G₁ i) (fun u hu => (hG i).eq_of_old_outside hu) u hOut
      have hOldEq : (T.framed k).wCore p = sphereLocalCoreMap4D (V.G₁ i) u (sphereLocalCoord4D u) :=
        hOld.trans (p1a_sphere_local_core_at _ _).symm
      have hsg := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hOldEq).mpr
        (R.G_transv k (hLL hk) p hp i u)
      have hg := p1a_transverseSign_congr_nhds P.orient (α := (T.framed k).wCore) (x := p) EventuallyEq.rfl hgerm
      exact ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
        (fun h => hsg (hg.symm.trans h))) hEq
  · intro k hk p hp a b hab hEq hW
    by_cases hIn : (T.framed k).wCore p ∈ UG
    · exact hLocalDouble k hk p hp hIn a b hab hEq hW
    · have hpL : p ∈ parabLens2D := ⟨hp.1.le,hp.2.1.le,hp.2.2.le⟩
      have ha := hAtOutside k hk p hpL hIn a hW
      have hb := hAtOutside k hk p hpL hIn b (hW.trans hEq)
      exact R.no_sheet_double k (hLL hk) p hp a b hab
        (ha.symm.trans (hEq.trans hb)) (hW.trans ha)
  · intro k hk l hl hkl p hp q hq hWW a hW
    by_cases hIn : (T.framed k).wCore p ∈ UG
    · exact hLocalForeign k hk l hl hkl p hp q hq hIn hWW a hW
    · exact R.no_foreign_sheet_hit k (hLL hk) l (hLL hl) hkl p hp q hq hWW a
        (hW.trans (hAtOutside k hk p hp hIn a hW))

end

#print axioms Stage3PendingGeometry.initial
#print axioms Stage3PendingGeometry.finite_current_strict_hits
#print axioms Stage3PendingGeometry.of_supported_edits
end Poincare4DModern.Core
