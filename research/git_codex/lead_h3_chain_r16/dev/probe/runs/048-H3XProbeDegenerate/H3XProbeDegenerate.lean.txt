import H3XProbeMaster

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton
open H2R5 H2R5PortBridge H3
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Q : JointExportR4 B} {T : RawMiddle B.core} {a : H3aCertificateR3 T}
  {N : PassNormalization T} {C : PostPassConfiguration N}

theorem passed_point_in_bare_middle
    (c : HandlePassCertificateR2 (a.toR2 Q.flowExport.flow) N C)
    (i : ℕ) (k : Fin (B.core.raw.Xhandles i).three) (s : Sphere2) :
    (N.descending i k s).val ∈ (B.core.raw.Xhandles i).middle := by
  let k' : Fin (c.passed i).three := Fin.cast (c.three_eq i).symm k
  have he : ((c.passed i).descending k' s).val = (N.descending i k s).val := by
    simpa [k'] using c.descending_eq i k' s
  rw [← he, ← c.middle_eq i]
  exact ((c.passed i).descending k' s).property

theorem every_augmented_column_hits_bare_middle
    (c : HandlePassCertificateR2 (a.toR2 Q.flowExport.flow) N C)
    (i : ℕ) (α : AIndex T i) :
    ∃ y : (T.Xsystem i).domain α, y ∈ (T.Xsystem i).mainSection α ∧
      ((T.Xsystem i).ascending α y).val ∈ (B.core.raw.Xhandles i).middle := by
  let k := (N.matching i).symm α
  have h : N.matching i k = α := (N.matching i).apply_symm_apply α
  let p : SheetIntersection N i k α := h ▸ C.standard i k
  refine ⟨p.ap, C.on_main i k α p, ?_⟩
  change (ascending T i α p.ap).val ∈ _
  rw [← p.equal]
  exact passed_point_in_bare_middle c i k p.d

theorem h3c_fails_if_column_misses_main
    (ha : G0middleR3 Q.flowExport.flow T a) (i : ℕ) (α : AIndex T i)
    (hm : ∀ y ∈ (T.Xsystem i).mainSection α,
      ((T.Xsystem i).ascending α y).val ∉ (B.core.raw.Xhandles i).middle) :
    ¬ H3cTargetR4 B Q := by
  intro hc
  obtain ⟨_, _, c, _⟩ := c_on_chosen hc a ha
  obtain ⟨y, hy, hy'⟩ := every_augmented_column_hits_bare_middle c i α
  exact hm y hy hy'

theorem raw_column_hits_bare_middle (hn : AugmentedNonsingular T) (i : ℕ) (α : AIndex T i) :
    ∃ y : (T.Xsystem i).domain α, y ∈ (T.Xsystem i).mainSection α ∧
      ((T.Xsystem i).ascending α y).val ∈ (B.core.raw.Xhandles i).middle := by
  by_contra! hempty
  let q := T.unverifiedCoefficients i
  have hq (k : Fin (B.core.raw.Xhandles i).three) : q.hits k α = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨y, hy, he⟩ := q.on_main k α p hp
    have hh : p ∈ (↑(q.hits k α) : Set (T.M1 i)) := hp
    rw [q.exact_hits] at hh
    obtain ⟨x, hx⟩ := hh.1
    apply hempty y hy
    rw [he, ← hx]
    exact ((B.core.raw.Xhandles i).descending k x).property
  obtain ⟨v, hv⟩ := (hn i).2 (fun _ => 1)
  have h := congrFun hv α
  change q.intersectionMap v α = 1 at h
  simp [Section10SkeletonR2.SignedIntersectionsR2.intersectionMap,
    Section10SkeletonR2.SignedIntersectionsR2.entry, hq] at h

theorem B_target_height_constant {X : PostPassTowers N C} {J : RequestFamily N C X}
    (d : H3dCertificateR3 Q.flowExport.flow a X J) (i : ℕ) (j : Fin (T.Bconstructed i).count)
    (x y : T.N i 7) : Q.flowExport.flow.height x.val = Q.flowExport.flow.height y.val := by
  have h := ((J.Bmorse i j).target_level x).trans ((J.Bmorse i j).target_level y).symm
  rwa [d.base.B_flow i j] at h

theorem B_source_height_constant {X : PostPassTowers N C} {J : RequestFamily N C X}
    (d : H3dCertificateR3 Q.flowExport.flow a X J) (i : ℕ) (j : Fin (T.Bconstructed i).count)
    (x y : T.BthreadLevel i) : Q.flowExport.flow.height x.val = Q.flowExport.flow.height y.val := by
  have h := ((J.Bmorse i j).source_level x).trans ((J.Bmorse i j).source_level y).symm
  rwa [d.base.B_flow i j] at h

theorem X_height_constant {X : PostPassTowers N C} {J : RequestFamily N C X}
    (d : H3dCertificateR3 Q.flowExport.flow a X J) (i : ℕ) (j : Fin (X.XT i).count)
    (x y : T.M2 i) : Q.flowExport.flow.height x.val = Q.flowExport.flow.height y.val := by
  have h := ((J.Xmorse i j).source_level x).trans ((J.Xmorse i j).source_level y).symm
  rwa [d.base.X_flow i j] at h

theorem h3d_fails_if_B_target_nonlevel
    (ha : G0middleR3 Q.flowExport.flow T a)
    (c : HandlePassCertificateR2 (a.toR2 Q.flowExport.flow) N C)
    (hc : G0pass (a.toR2 Q.flowExport.flow) N C c)
    (i : ℕ) (j : Fin (T.Bconstructed i).count) (x y : T.N i 7)
    (hne : Q.flowExport.flow.height x.val ≠ Q.flowExport.flow.height y.val) :
    ¬ H3dTargetR4 B Q := by
  intro hd
  obtain ⟨_, _, ⟨d⟩⟩ := d_on_chosen hd a ha N C c hc
  exact hne (B_target_height_constant d i j x y)

theorem h3d_fails_if_X_excess_nonlevel
    (ha : G0middleR3 Q.flowExport.flow T a)
    (c : HandlePassCertificateR2 (a.toR2 Q.flowExport.flow) N C)
    (hc : G0pass (a.toR2 Q.flowExport.flow) N C c)
    (i : ℕ) (e : IntersectionEvent N i) (he : Excess C e)
    (x y : T.M2 i) (hne : Q.flowExport.flow.height x.val ≠ Q.flowExport.flow.height y.val) :
    ¬ H3dTargetR4 B Q := by
  intro hd
  obtain ⟨X, _, ⟨d⟩⟩ := d_on_chosen hd a ha N C c hc
  let j := ((X.coverage i).symm ⟨e, he⟩).1
  exact hne (X_height_constant d i j x y)

theorem zero_rows_is_nonsingular (i : ℕ)
    (hD : IsEmpty (Fin (B.core.raw.Xhandles i).three)) (hA : IsEmpty (AIndex T i)) :
    Bijective (T.unverifiedCoefficients i).intersectionMap :=
  ⟨fun _ _ _ => funext fun k => (hD.false k).elim,
    fun _f => ⟨0, funext fun k => (hA.false k).elim⟩⟩

#print axioms h3c_fails_if_column_misses_main
#print axioms raw_column_hits_bare_middle
#print axioms h3d_fails_if_B_target_nonlevel
#print axioms h3d_fails_if_X_excess_nonlevel
#print axioms zero_rows_is_nonsingular
end Poincare4D.H3X
