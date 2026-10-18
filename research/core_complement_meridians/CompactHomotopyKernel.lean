import FiniteNormalChartKernel

/-! Remove compactness of the whole immersed surface from the kernel
argument. The actual nullhomotopy square has compact image, and only that
image is covered by finitely many actual normal charts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace Poincare4D.ComplementMeridians.CompactHomotopyKernel
open FiniteNormalChartSurjectivity FiniteNormalChartKernel
open DifferentialGeometry.Topology.VanKampen
variable {M : Type*} [TopologicalSpace M]

theorem compact_cover_with_nullity {S K : Set M} (hS : IsClosed S) (hK : IsCompact K)
    (hlocal : ∀ p ∈ S, ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ IsSimplyConnected V ∧
      IsPathConnected (Sᶜ ∩ V) ∧
      ∀ (z : ↑(Sᶜ ∩ V)) (g : FundamentalGroup (↑(Sᶜ ∩ V)) z),
        FundamentalGroup.map (interToLeft Sᶜ V) z g = 1) :
    ∃ (n : ℕ) (V : ℕ → Set M),
      (∀ i < n, IsOpen (V i) ∧ IsSimplyConnected (V i) ∧ IsPathConnected (Sᶜ ∩ V i)) ∧
      (∀ i < n, ∀ (z : ↑(Sᶜ ∩ V i)) (g : FundamentalGroup (↑(Sᶜ ∩ V i)) z),
        FundamentalGroup.map (interToLeft Sᶜ (V i)) z g = 1) ∧ K ⊆ region Sᶜ V n := by
  classical
  choose V hV hxV hSC hPC hkill using (fun p : S => hlocal p.val p.property)
  obtain ⟨t,ht⟩ := (hK.inter_right hS).elim_finite_subcover V hV (by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp.2⟩,hxV ⟨p,hp.2⟩⟩)
  let n := Fintype.card t
  let e : Fin n ≃ t := (Fintype.equivFin t).symm
  let C : ℕ → Set M := fun i => if hi : i<n then V (e ⟨i,hi⟩).val else ∅
  refine ⟨n,C,?_,?_,?_⟩
  · intro i hi
    simpa only [C,dite_eq_left hi] using
      ⟨hV (e ⟨i,hi⟩).val,hSC (e ⟨i,hi⟩).val,hPC (e ⟨i,hi⟩).val⟩
  · intro i hi
    have he : C i = V (e ⟨i,hi⟩).val := dite_eq_left hi
    rw [he]
    exact hkill (e ⟨i,hi⟩).val
  · intro p hpK
    rw [LocalComplement.mem_region_iff]
    by_cases hp : p∈S
    · obtain ⟨q,hqt,hpq⟩ := mem_iUnion₂.mp (ht ⟨hpK,hp⟩)
      obtain ⟨j,hj⟩ := e.surjective ⟨q,hqt⟩
      refine Or.inr ⟨j.val,j.isLt,?_⟩
      simpa only [C,dite_eq_left j.isLt,hj] using hpq
    · exact Or.inl hp

/-- Local normal-chart nullity implies injectivity for a closed surface
set even when it is noncompact. The whole nullhomotopy is lifted to a
finite actual region, where injectivity has already been proved. -/
theorem complement_injective [ConnectedSpace M] [LocallyPathConnectedSpace M]
    {S : Set M} (hS : IsClosed S) (hb : LocalComplement.ChartBasis S)
    (hlocal : ∀ p ∈ S, ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ IsSimplyConnected V ∧
      IsPathConnected (Sᶜ ∩ V) ∧
      ∀ (z : ↑(Sᶜ ∩ V)) (g : FundamentalGroup (↑(Sᶜ ∩ V)) z),
        FundamentalGroup.map (interToLeft Sᶜ V) z g = 1)
    (x : ↥(Sᶜ : Set M)) :
    Function.Injective (FundamentalGroup.map (subsetToAmbient Sᶜ) x) := by
  apply (injective_iff_map_eq_one (FundamentalGroup.map (subsetToAmbient Sᶜ) x)).mpr
  intro g
  rcases g with ⟨g⟩
  induction g using Path.Homotopic.Quotient.ind with
  | mk p =>
    intro hg
    have hp : (p.map (subsetToAmbient Sᶜ).continuous).Homotopic (Path.refl x.val) :=
      Quotient.exact (congrArg CategoryTheory.End.asHom hg)
    obtain ⟨H⟩ := hp
    obtain ⟨n,V,hV,hkill,hcov⟩ := compact_cover_with_nullity hS (isCompact_range H.continuous) hlocal
    let i := FiniteNormalChartSurjectivity.inclusion (subset_region Sᶜ V n)
    let P := p.map i.continuous
    let H' : P.Homotopy (Path.refl (i x)) :=
      { toFun := fun z => ⟨H z,hcov ⟨z,rfl⟩⟩
        continuous_toFun := H.continuous.subtype_mk _
        map_zero_left := fun t => Subtype.ext (H.map_zero_left t)
        map_one_left := fun t => Subtype.ext (H.map_one_left t)
        prop' := fun t s hs => Subtype.ext (H.prop' t s hs) }
    have hz : FundamentalGroup.map i x (FundamentalGroup.fromPath ⟦p⟧) = 1 := by
      apply CategoryTheory.End.ext
      exact Quotient.sound ⟨H'⟩
    apply (finite_region_bijective hS hb n hV hkill x).injective
    rw [map_one]
    exact hz

/-- Removing a closed normal image preserves pi-one once the actual local
meridians die. Compactness of the whole image is not needed. -/
theorem complement_bijective [ConnectedSpace M] [LocallyPathConnectedSpace M]
    {S : Set M} (hS : IsClosed S) (hb : LocalComplement.ChartBasis S)
    (hlocal : ∀ p ∈ S, ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ IsSimplyConnected V ∧
      IsPathConnected (Sᶜ ∩ V) ∧
      ∀ (z : ↑(Sᶜ ∩ V)) (g : FundamentalGroup (↑(Sᶜ ∩ V)) z),
        FundamentalGroup.map (interToLeft Sᶜ V) z g = 1)
    (x : ↥(Sᶜ : Set M)) :
    Function.Bijective (FundamentalGroup.map (subsetToAmbient Sᶜ) x) :=
  ⟨complement_injective hS hb hlocal x,LocalComplement.complement_surjective hS hb x⟩

end Poincare4D.ComplementMeridians.CompactHomotopyKernel
