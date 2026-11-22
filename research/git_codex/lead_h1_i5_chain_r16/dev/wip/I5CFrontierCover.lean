import I5CStatements
import H1I2LocalNeat
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# §10 H1 Improvement 5 (`I5C`) — Compact Neat Frontier Local Geometry & Metrizability

Proves the geometric foundations for L1 (`FrontierPi1FGLeaf U`):
* `ambient_stronglyLocallyContractible`: `StronglyLocallyContractibleSpace (W U)`.
* `frontier_hasLocalRetraction`: local level-flow retraction onto `frontier X`.
* `frontier_semilocally_sc`: every point of `frontier X` has a neighborhood whose paths with
  matching endpoints are homotopic in `frontier X`.
* `frontier_metrizable`: every compact `frontier X` is second-countable and metrizable.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I5C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Strong local contractibility of `W U` -/

private theorem euclidean4_stronglyLocallyContractible :
    StronglyLocallyContractibleSpace Euclidean4 := by
  apply StronglyLocallyContractibleSpace.of_bases (fun x : Euclidean4 => nhds_basis_ball)
  intro x r hr
  exact (convex_ball x r).contractibleSpace ⟨x, mem_ball_self hr⟩

private theorem charted_stronglyLocallyContractible {H X : Type*} [TopologicalSpace H]
    [StronglyLocallyContractibleSpace H] [TopologicalSpace X] [ChartedSpace H X] :
    StronglyLocallyContractibleSpace X := by
  have hb : ∀ x : X, (𝓝 x).HasBasis
      (fun s : Set H => s ∈ 𝓝 (chartAt H x x) ∧ ContractibleSpace s ∧
        s ⊆ (chartAt H x).target) (fun s => (chartAt H x).symm '' s) := by
    intro x
    rw [← (chartAt H x).symm_map_nhds_eq (mem_chart_source H x)]
    exact ((contractible_basis (chartAt H x x)).hasBasis_self_subset
      (chart_target_mem_nhds H x)).map _
  apply StronglyLocallyContractibleSpace.of_bases hb
  rintro x s ⟨_, hc, hsub⟩
  letI : ContractibleSpace s := hc
  exact ((chartAt H x).symm.homeomorphOfImageSubsetSource hsub rfl).symm.contractibleSpace

private theorem unitInterval_stronglyLocallyContractible :
    StronglyLocallyContractibleSpace unitInterval := by
  apply StronglyLocallyContractibleSpace.of_bases (fun x : unitInterval => nhds_basis_ball)
  intro x r hr
  let s : Set ℝ := ball (x : ℝ) r ∩ Icc 0 1
  have hs : Convex ℝ s := (convex_ball (x : ℝ) r).inter (convex_Icc 0 1)
  letI : ContractibleSpace s := hs.contractibleSpace ⟨(x : ℝ), mem_ball_self hr, x.property⟩
  let e : ↥(ball x r) ≃ₜ s :=
    { toFun := fun q => ⟨(q.val : ℝ), by simpa [mem_ball, Subtype.dist_eq] using q.property, q.val.property⟩
      invFun := fun q => ⟨⟨q.val, q.property.2⟩, by simpa [mem_ball, Subtype.dist_eq] using q.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.contractibleSpace

private theorem prod_stronglyLocallyContractible {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [StronglyLocallyContractibleSpace X] [StronglyLocallyContractibleSpace Y] :
    StronglyLocallyContractibleSpace (X × Y) := by
  have hb : ∀ p : X × Y, (𝓝 p).HasBasis
      (fun ab : Set X × Set Y => (ab.1 ∈ 𝓝 p.1 ∧ ContractibleSpace ab.1) ∧
        (ab.2 ∈ 𝓝 p.2 ∧ ContractibleSpace ab.2))
      (fun ab => ab.1 ×ˢ ab.2) := fun p => by
    rw [nhds_prod_eq]
    exact (contractible_basis p.1).prod (contractible_basis p.2)
  apply StronglyLocallyContractibleSpace.of_bases hb
  rintro p ⟨A, B⟩ ⟨⟨_, hA⟩, ⟨_, hB⟩⟩
  letI : ContractibleSpace A := hA
  letI : ContractibleSpace B := hB
  exact (Homeomorph.Set.prod A B).contractibleSpace

private theorem open_stronglyLocallyContractible {Z : Type*} [TopologicalSpace Z]
    [StronglyLocallyContractibleSpace Z] {O : Set Z} (hO : IsOpen O) :
    StronglyLocallyContractibleSpace O := by
  have hb : ∀ x : O, (𝓝 x).HasBasis
      (fun s : Set Z => s ∈ 𝓝 x.val ∧ ContractibleSpace s ∧ s ⊆ O)
      (fun s => (Subtype.val : O → Z) ⁻¹' s) := fun x => by
    rw [nhds_induced]
    exact ((contractible_basis x.val).hasBasis_self_subset (hO.mem_nhds x.property)).comap _
  apply StronglyLocallyContractibleSpace.of_bases hb
  rintro x s ⟨_, hc, hsub⟩
  letI : ContractibleSpace s := hc
  let e : ↥((Subtype.val : O → Z) ⁻¹' s) ≃ₜ s :=
    { toFun := fun q => ⟨q.val.val, q.property⟩
      invFun := fun q => ⟨⟨q.val, hsub q.property⟩, q.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.contractibleSpace

theorem ambient_stronglyLocallyContractible : StronglyLocallyContractibleSpace (W U) := by
  letI : StronglyLocallyContractibleSpace Euclidean4 := euclidean4_stronglyLocallyContractible
  letI : StronglyLocallyContractibleSpace P := charted_stronglyLocallyContractible (H := Euclidean4)
  letI : StronglyLocallyContractibleSpace unitInterval := unitInterval_stronglyLocallyContractible
  letI : StronglyLocallyContractibleSpace (P × unitInterval) := prod_stronglyLocallyContractible
  exact open_stronglyLocallyContractible (CappedBoundary.cappedOpen U).isOpen

/-! ## Local retraction and semi-local simple connectivity of `frontier X` -/

theorem frontier_hasLocalRetraction {X : Set (W U)} (N : NeatFrontier U X) :
    HasLocalRetraction (frontier X) := by
  intro a
  have hlevel : N.ρ a.val = N.c := (neat_frontier_eq N).subset a.property
  obtain ⟨R, hR, haR, ε, hε, ⟨C⟩⟩ :=
    hcCompactLevelCollarsTarget_holds X N {a.val} isCompact_singleton
      (fun w hw => by rw [mem_singleton_iff.mp hw]; exact hlevel)
  let O : Set (W U) := R ∩ {w | |N.c - N.ρ w| < ε}
  have hO : IsOpen O := hR.inter
    (isOpen_lt (continuous_const.sub N.smooth.continuous).abs continuous_const)
  have haO : a.val ∈ O := ⟨haR (mem_singleton _), by simp [hlevel, hε]⟩
  let clock : O → ℝ := fun w => N.c - N.ρ w.val
  have ht : Continuous clock := continuous_const.sub (N.smooth.continuous.comp continuous_subtype_val)
  have htime (w : O) : clock w ∈ Ioo (-ε) ε := abs_lt.mp w.property.2
  let f : O → W U := fun w => C.fflow (w.val, clock w)
  have hf : Continuous f := C.fflow_smooth.continuousOn.comp_continuous
    (continuous_subtype_val.prodMk ht) (fun w => ⟨w.property.1, htime w⟩)
  have hf_fr (w : O) : f w ∈ frontier X := by
    rw [neat_frontier_eq N]
    change N.ρ (C.fflow (w.val, clock w)) = N.c
    rw [C.fflow_level w.val w.property.1 (clock w) (htime w)]
    dsimp [clock]; ring
  refine ⟨O, hO, haO, fun w => ⟨f w, hf_fr w⟩, hf.subtype_mk _, ?_⟩
  intro w hw
  have hrho : N.ρ w.val = N.c := (neat_frontier_eq N).subset hw
  have hc : clock w = 0 := sub_eq_zero.mpr hrho.symm
  change C.fflow (w.val, clock w) = w.val
  rw [hc]
  exact C.fflow_zero w.val w.property.1

theorem frontier_locallyPathConnected {X : Set (W U)} (N : NeatFrontier U X) :
    LocallyPathConnectedSpace (frontier X) := by
  letI := ambient_locallyPathConnected (U := U)
  exact locallyPathConnected_of_localRetraction (frontier_hasLocalRetraction N)

theorem frontier_semilocally_sc {X : Set (W U)} (N : NeatFrontier U X) :
    ∀ a : frontier X, ∃ A : Set (frontier X), A ∈ 𝓝 a ∧
      ∀ {x y : frontier X} (p q : Path x y), range p ⊆ A → range q ⊆ A → p.Homotopic q := by
  letI := ambient_stronglyLocallyContractible (U := U)
  intro a
  obtain ⟨O, hO, haO, r, hr, hfix⟩ := frontier_hasLocalRetraction N a
  obtain ⟨B, ⟨hB_nhds, hB_con, hBO⟩⟩ :=
    ((contractible_basis a.val).hasBasis_self_subset (hO.mem_nhds haO)).ex_mem
  letI : ContractibleSpace B := hB_con
  letI : SimplyConnectedSpace B := SimplyConnectedSpace.ofContractible B
  let A : Set (frontier X) := (Subtype.val : frontier X → W U) ⁻¹' B
  refine ⟨A, continuous_subtype_val.continuousAt.preimage_mem_nhds hB_nhds, ?_⟩
  intro x y p q hp hq
  have hxB : x.val ∈ B := hp ⟨0, p.source⟩
  have hyB : y.val ∈ B := hp ⟨1, p.target⟩
  let pB : Path (⟨x.val, hxB⟩ : B) ⟨y.val, hyB⟩ :=
    { toFun := fun t => ⟨(p t).val, hp ⟨t, rfl⟩⟩
      continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (Subtype.val : frontier X → W U) p.source)
      target' := Subtype.ext (congrArg (Subtype.val : frontier X → W U) p.target) }
  let qB : Path (⟨x.val, hxB⟩ : B) ⟨y.val, hyB⟩ :=
    { toFun := fun t => ⟨(q t).val, hq ⟨t, rfl⟩⟩
      continuous_toFun := (continuous_subtype_val.comp q.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (Subtype.val : frontier X → W U) q.source)
      target' := Subtype.ext (congrArg (Subtype.val : frontier X → W U) q.target) }
  have hhomB : pB.Homotopic qB :=
    Path.Homotopic.Quotient.eq.mp
      ((inferInstance : Subsingleton (Path.Homotopic.Quotient (⟨x.val, hxB⟩ : B) ⟨y.val, hyB⟩)).elim _ _)
  let rB : C(B, frontier X) :=
    ⟨fun z => r ⟨z.val, hBO z.property⟩, hr.comp (continuous_subtype_val.subtype_mk _)⟩
  have hmap : (pB.map rB.continuous).Homotopic (qB.map rB.continuous) := hhomB.map rB
  have ha : rB ⟨x.val, hxB⟩ = x := Subtype.ext (hfix ⟨x.val, hBO hxB⟩ x.property)
  have hb : rB ⟨y.val, hyB⟩ = y := Subtype.ext (hfix ⟨y.val, hBO hyB⟩ y.property)
  have hcast : ((pB.map rB.continuous).cast ha.symm hb.symm).Homotopic
      ((qB.map rB.continuous).cast ha.symm hb.symm) := by
    have : ∀ {a₁ b₁ a₂ b₂ : frontier X} {u v : Path a₁ b₁}, u.Homotopic v → (h₁ : a₂ = a₁) → (h₂ : b₂ = b₁) →
        (u.cast h₁ h₂).Homotopic (v.cast h₁ h₂) := by rintro _ _ _ _ _ _ h rfl rfl; exact h
    exact this hmap ha.symm hb.symm
  have h1 : (pB.map rB.continuous).cast ha.symm hb.symm = p := by
    ext t; exact hfix ⟨(p t).val, hBO (hp ⟨t, rfl⟩)⟩ (p t).property
  have h2 : (qB.map rB.continuous).cast ha.symm hb.symm = q := by
    ext t; exact hfix ⟨(q t).val, hBO (hq ⟨t, rfl⟩)⟩ (q t).property
  rwa [h1, h2] at hcast

/-! ## Second-countability and metrizability of compact `frontier X` -/

theorem frontier_metrizable {X : Set (W U)} (hcomp : IsCompact (frontier X)) :
    MetrizableSpace (frontier X) := by
  classical
  have : CompactSpace (frontier X) := isCompact_iff_compactSpace.mp hcomp
  let V : frontier X → Set (frontier X) := fun a =>
    (fun z : frontier X => z.val.val.1) ⁻¹' (chartAt Euclidean4 a.val.val.1).source
  have hV_open : ∀ a, IsOpen (V a) := fun a =>
    (chartAt Euclidean4 a.val.val.1).open_source.preimage
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hV_mem : ∀ a, a ∈ V a := fun a => mem_chart_source Euclidean4 a.val.val.1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV_open fun a _ =>
    mem_iUnion.mpr ⟨a, hV_mem a⟩
  have hV_sc : ∀ a : frontier X, SecondCountableTopology (V a) := fun a => by
    let e := (chartAt Euclidean4 a.val.val.1).toHomeomorphSourceTarget
    let ψ : V a → ↥((chartAt Euclidean4 a.val.val.1).source) × unitInterval :=
      fun z => (⟨z.val.val.val.1, z.property⟩, z.val.val.val.2)
    have hψ_ind : IsInducing ψ := by
      have h1 : IsInducing (fun w : V a => w.val.val.val) :=
        (IsInducing.subtypeVal.comp IsInducing.subtypeVal).comp IsInducing.subtypeVal
      have h2 : IsInducing (fun p : ↥((chartAt Euclidean4 a.val.val.1).source) × unitInterval =>
          (p.1.val, p.2)) := IsInducing.subtypeVal.prodMap IsInducing.id
      exact (IsInducing.of_comp (continuous_subtype_val.subtype_mk _ |>.prodMk
        (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))))
        h2.continuous (by simpa [Function.comp_def, ψ] using h1))
    have hφ_ind : IsInducing ((e.prodCongr (Homeomorph.refl unitInterval)) ∘ ψ) :=
      (e.prodCongr (Homeomorph.refl unitInterval)).isInducing.comp hψ_ind
    exact hφ_ind.secondCountableTopology
  have hbasis_ex : ∀ a : t, ∃ B : Set (Set (V a.val)), B.Countable ∧ IsTopologicalBasis B := fun a => by
    letI := hV_sc a.val
    obtain ⟨b, hb_cnt, _, hb_bas⟩ := exists_countable_basis (V a.val)
    exact ⟨b, hb_cnt, hb_bas⟩
  choose Bs hBs_cnt hBs_bas using hbasis_ex
  let Btot : Set (Set (frontier X)) :=
    ⋃ a : t, (fun s : Set (V a.val) => (Subtype.val : V a.val → frontier X) '' s) '' Bs a
  have hBtot_cnt : Btot.Countable := countable_iUnion fun a => (hBs_cnt a).image _
  have hBtot_bas : IsTopologicalBasis Btot := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro u hu
      obtain ⟨a, s, hs, rfl⟩ := by
        obtain ⟨_, ⟨a, rfl⟩, ⟨s, hs, rfl⟩⟩ := mem_iUnion.mp hu
        exact ⟨a, s, hs, rfl⟩
      exact (hV_open a.val).isOpenMap_subtype_val s ((hBs_bas a).isOpen hs)
    · intro z O hzO hO
      obtain ⟨a, hat, hza⟩ := mem_iUnion₂.mp (ht (mem_univ z))
      let za : V a := ⟨z, hza⟩
      have hpre : IsOpen ((Subtype.val : V a → frontier X) ⁻¹' O) :=
        hO.preimage continuous_subtype_val
      obtain ⟨s, hsB, hzs, hsO⟩ := (hBs_bas ⟨a, hat⟩).isOpen_iff.mp hpre za hzO
      refine ⟨(Subtype.val : V a → frontier X) '' s, ?_, ⟨za, hzs, rfl⟩, ?_⟩
      · exact mem_iUnion.mpr ⟨⟨a, hat⟩, ⟨s, hsB, rfl⟩⟩
      · rintro _ ⟨w, hw, rfl⟩; exact hsO hw
  have : SecondCountableTopology (frontier X) := ⟨⟨Btot, hBtot_cnt, hBtot_bas.eq_generateFrom⟩⟩
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable (frontier X)

end Poincare4D.H1.Handle.I5C
