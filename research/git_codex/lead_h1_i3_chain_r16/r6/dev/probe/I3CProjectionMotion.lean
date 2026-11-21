import I3CProjectedBoundaries

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A graph control on a compact parameter space induces a single open
diagonal for motion in the target, including repeated values of the read. -/
theorem compact_read_diagonal {T M : Type*} [TopologicalSpace T] [CompactSpace T]
    [TopologicalSpace M] [T2Space M] {f : T → M} (hf : Continuous f)
    {Q : Set (T × M)} (hQ : IsOpen Q) (hGraph : ∀ t, (t,f t) ∈ Q) :
    ∃ O : Set (M × M), IsOpen O ∧ (∀ x, (x,x) ∈ O) ∧
      ∀ t y, (f t,y) ∈ O → (t,y) ∈ Q := by
  let bad : Set (T × (M × M)) := {z | f z.1 = z.2.1 ∧ (z.1,z.2.2) ∉ Q}
  have hbad : IsClosed bad :=
    (isClosed_eq (hf.comp continuous_fst) continuous_snd.fst).inter
      (hQ.preimage (continuous_fst.prodMk continuous_snd.snd)).isClosed_compl
  refine ⟨(Prod.snd '' bad)ᶜ,(isClosedMap_snd_of_compactSpace _ hbad).isOpen_compl,?_,?_⟩
  · rintro x ⟨⟨t,xy⟩,ht,rfl⟩
    have e : f t = x := ht.1
    exact ht.2 (e ▸ hGraph t)
  · intro t y h
    by_contra hn
    exact h ⟨(t,(f t,y)),⟨rfl,hn⟩,rfl⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
variable {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {A : Presentation X}

theorem AnchoredCollarBatch.avoid_projected_periodic_arc (F : AnchoredCollarBatch R m b N A)
    {γ : ℝ → P} (hγ : ContMDiff 𝓘(ℝ) boundaryBaseModel ∞ γ) (hp : Periodic γ 1)
    {S V : Set ℝ} (hS : IsCompact S) (hV : IsOpen V)
    (hVp : ∀ t, t ∈ V ↔ t + 1 ∈ V)
    (hFixed : ∀ t ∈ S, t ∉ V → γ t ∉ F.projectedBoundaries)
    {O : Set (P × P)} (hO : IsOpen O) (hDiag : ∀ x, (x,x) ∈ O) :
    ∃ g : ℝ → P, ContMDiff 𝓘(ℝ) boundaryBaseModel ∞ g ∧ Periodic g 1 ∧
      (∀ t, (γ t,g t) ∈ O) ∧
      EqOn g γ Vᶜ ∧ ∀ t ∈ S, g t ∉ F.projectedBoundaries := by
  classical
  let e := Fintype.equivFin (Fin A.count × Bool)
  obtain ⟨g,hg,hgp,hn,hfix,hAv⟩ :=
    avoid_compact_native_arc_rel_tips (n := 4) (I := boundaryBaseModel) (by decide)
      hγ hp hS hV hVp (fun j => F.projectedBoundaryRead (e.symm j)) (fun _ => Icc 0 1)
      (fun _ => isCompact_Icc) (fun j => F.projectedBoundaryRead_smooth (e.symm j))
      (fun t ht htV j h => hFixed t ht htV (mem_iUnion.mpr ⟨e.symm j,h⟩)) hO hDiag
  refine ⟨g,hg,hgp,hn,hfix,?_⟩
  intro t ht hZ
  obtain ⟨j,hj⟩ := mem_iUnion.mp hZ
  exact disjoint_left.mp (hAv (e j)) ⟨t,ht,rfl⟩ (by simpa using hj)

end Poincare4D.H1.Handle.I3C
