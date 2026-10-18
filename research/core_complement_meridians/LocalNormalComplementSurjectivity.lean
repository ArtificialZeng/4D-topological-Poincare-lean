import FiniteNormalChartSurjectivity

/-! Local normal-complement chart bases pass to arbitrary open subspaces.
Only the compact image of a loop is covered; the surface in that open
subspace need not be compact. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.ComplementMeridians.LocalComplement
open Set Topology Metric
open FiniteNormalChartSurjectivity
variable {X : Type*} [TopologicalSpace X]

/-- The ordinary small-chart consequence of actual regular/crossing
normal coordinates. No fundamental-group conclusion is an input. -/
def ChartBasis (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ W : Set X, IsOpen W → x ∈ W →
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      IsSimplyConnected V ∧ IsPathConnected (Sᶜ ∩ V)

def nested {V W : Set X} (h : V ⊆ W) :
    (Subtype.val ⁻¹' V : Set W) ≃ₜ V where
  toFun p := ⟨p.val.val,p.property⟩
  invFun p := ⟨⟨p.val,h p.property⟩,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The literal basis property is inherited by EVERY open ambient
subspace, without compactness of S intersected with that subspace. -/
theorem ChartBasis.open_subspace {S W : Set X} (hb : ChartBasis S) (hW : IsOpen W) :
    ChartBasis (Subtype.val ⁻¹' S : Set W) := by
  intro x hx O hO hxO
  have hAO : IsOpen (Subtype.val '' O : Set X) := hW.isOpenEmbedding_subtypeVal.isOpenMap _ hO
  obtain ⟨V,hV,hxV,hVO,hSC,hPC⟩ := hb x.val hx (Subtype.val '' O) hAO ⟨x,hxO,rfl⟩
  have hVW : V ⊆ W := hVO.trans (by rintro _ ⟨p,hp,rfl⟩; exact p.property)
  let A : Set W := Subtype.val ⁻¹' V
  have hSC' : IsSimplyConnected A := by
    let := hSC.simplyConnectedSpace
    exact (nested hVW).toHomotopyEquiv.simplyConnectedSpace
  have hPC' : IsPathConnected ((Subtype.val ⁻¹' S : Set W)ᶜ ∩ A) := by
    let e : (↑((Subtype.val ⁻¹' S : Set W)ᶜ ∩ A)) ≃ₜ (↑(Sᶜ ∩ V)) :=
      nested (V := Sᶜ ∩ V) (W := W) (inter_subset_right.trans hVW)
    let := isPathConnected_iff_pathConnectedSpace.mp hPC
    let := e.symm.pathConnectedSpace
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  refine ⟨A,hV.preimage continuous_subtype_val,hxV,?_,hSC',hPC'⟩
  intro p hp
  obtain ⟨q,hq,heq⟩ := hVO hp
  exact (Subtype.ext heq : q=p) ▸ hq

theorem ChartBasis.dense_complement {S : Set X} (hb : ChartBasis S) : Dense Sᶜ := by
  intro x
  by_cases hx : x ∈ S
  · rw [_root_.mem_closure_iff]
    intro O hO hxO
    obtain ⟨V,hV,hxV,hVO,hSC,hPC⟩ := hb x hx O hO hxO
    obtain ⟨p,hp⟩ := hPC.nonempty
    exact ⟨p,hVO hp.2,hp.1⟩
  · exact subset_closure hx

theorem ChartBasis.pathConnected_complement [ConnectedSpace X] [LocallyPathConnectedSpace X]
    {S : Set X} (hS : IsClosed S) (hb : ChartBasis S) : IsPathConnected Sᶜ := by
  apply CoreReembedding.ConnectedComplementFromCharts.pathConnected_dense_open
    hS.isOpen_compl hb.dense_complement
  intro x
  by_cases hx : x ∈ S
  · obtain ⟨V,hV,hxV,hsub,hSC,hPC⟩ := hb x hx univ isOpen_univ (mem_univ x)
    exact ⟨V,hV,hxV,hPC⟩
  · obtain ⟨V,⟨hV,hxV,hPC⟩,hVU⟩ :=
      (isOpen_isPathConnected_basis x).mem_iff.mp (hS.isOpen_compl.mem_nhds hx)
    change V ⊆ Sᶜ at hVU
    exact ⟨V,hV,hxV,by rwa [inter_eq_right.mpr hVU]⟩

omit [TopologicalSpace X] in
theorem mem_region_iff (U : Set X) (V : ℕ → Set X) (n : ℕ) (x : X) :
    x ∈ region U V n ↔ x ∈ U ∨ ∃ i < n, x ∈ V i := by
  induction n with
  | zero => simp [region]
  | succ n hn =>
    simp only [region,mem_union,hn]
    constructor
    · rintro ((h|⟨i,hi,hx⟩)|h)
      · exact Or.inl h
      · exact Or.inr ⟨i,by omega,hx⟩
      · exact Or.inr ⟨n,by omega,h⟩
    · rintro (h|⟨i,hi,hx⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hin : i<n
        · exact Or.inl (Or.inr ⟨i,hin,hx⟩)
        · have he : i=n := by omega
          exact Or.inr (he ▸ hx)

/-- Only K intersected with the closed surface is compact. The entire
surface can be noncompact, which is essential for open-overlap consumers. -/
theorem compact_cover {S K : Set X} (hS : IsClosed S) (hb : ChartBasis S) (hK : IsCompact K) :
    ∃ (n : ℕ) (V : ℕ → Set X),
      (∀ i < n, IsOpen (V i) ∧ IsSimplyConnected (V i) ∧ IsPathConnected (Sᶜ ∩ V i)) ∧
      K ⊆ region Sᶜ V n := by
  classical
  choose V hV hxV hsub hSC hPC using
    (fun p : S => hb p.val p.property univ isOpen_univ (mem_univ p.val))
  obtain ⟨t,ht⟩ := (hK.inter_right hS).elim_finite_subcover V hV (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx.2⟩,hxV ⟨x,hx.2⟩⟩)
  let n := Fintype.card t
  let e : Fin n ≃ t := (Fintype.equivFin t).symm
  let C : ℕ → Set X := fun i => if hi : i<n then V (e ⟨i,hi⟩).val else ∅
  refine ⟨n,C,?_,?_⟩
  · intro i hi
    simpa only [C,dite_eq_left hi] using ⟨hV (e ⟨i,hi⟩).val,hSC (e ⟨i,hi⟩).val,hPC (e ⟨i,hi⟩).val⟩
  · intro x hxK
    rw [mem_region_iff]
    by_cases hxS : x∈S
    · obtain ⟨i,hit,hxi⟩ := mem_iUnion₂.mp (ht ⟨hxK,hxS⟩)
      obtain ⟨j,hj⟩ := e.surjective ⟨i,hit⟩
      refine Or.inr ⟨j.val,j.isLt,?_⟩
      simpa only [C,dite_eq_left j.isLt,hj] using hxi
    · exact Or.inl hxS

/-- A loop is lifted into a finite ACTUAL region covering its compact
image. Van Kampen, not a normal-generation field, then lifts its class to
the original complement. -/
theorem complement_surjective [ConnectedSpace X] [LocallyPathConnectedSpace X]
    {S : Set X} (hS : IsClosed S) (hb : ChartBasis S) (x : ↥(Sᶜ : Set X)) :
    Function.Surjective (FundamentalGroup.map
      (DifferentialGeometry.Topology.VanKampen.subsetToAmbient Sᶜ) x) := by
  intro g
  rcases g with ⟨g⟩
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ =>
    obtain ⟨n,V,hV,hcov⟩ := compact_cover hS hb (isCompact_range γ.continuous)
    let i := FiniteNormalChartSurjectivity.inclusion (subset_region Sᶜ V n)
    let j : C(region Sᶜ V n,X) := ⟨Subtype.val,continuous_subtype_val⟩
    let p : Path (i x) (i x) :=
      { toFun := fun t => ⟨γ t,hcov ⟨t,rfl⟩⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := by apply Subtype.ext; exact γ.source
        target' := by apply Subtype.ext; exact γ.target }
    obtain ⟨q,hq⟩ := finite_region_surjective hb.dense_complement hS.isOpen_compl
      (hb.pathConnected_complement hS) n hV x (FundamentalGroup.fromPath ⟦p⟧)
    refine ⟨q,?_⟩
    change FundamentalGroup.map (j.comp i) x q = _
    rw [map_comp]
    change FundamentalGroup.map j (i x) (FundamentalGroup.map i x q) = _
    rw [hq]
    apply CategoryTheory.End.ext
    rfl

/-- In particular, every connected open overlap inherits the full
surjectivity theorem, even when its surface part is not compact. -/
theorem connected_open_subspace_surjective [LocallyPathConnectedSpace X]
    {S W : Set X} (hS : IsClosed S) (hb : ChartBasis S) (hW : IsOpen W)
    [ConnectedSpace W] (x : ↥((Subtype.val ⁻¹' S : Set W)ᶜ)) :
    Function.Surjective (FundamentalGroup.map
      (DifferentialGeometry.Topology.VanKampen.subsetToAmbient
        (Subtype.val ⁻¹' S : Set W)ᶜ) x) := by
  let := hW.locallyPathConnectedSpace
  exact complement_surjective (hS.preimage continuous_subtype_val) (hb.open_subspace hW) x

end Poincare4D.ComplementMeridians.LocalComplement
