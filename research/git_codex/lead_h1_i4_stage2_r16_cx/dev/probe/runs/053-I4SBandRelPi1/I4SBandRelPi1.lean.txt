import I4SCompactBand
import I4SCompactRelative
import I3AInv2Helpers
import I3CHighSideMotion

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem based_pi1_fg_of_compact_lpc {A : Type} [TopologicalSpace A] [T2Space A]
    [CompactSpace A] [LocallyPathConnectedSpace A]
    (hSLSC : ∀ x : A, ∃ V : Set A, IsOpen V ∧ x ∈ V ∧ PathsHomotopicIn A V)
    (x : A) : ∃ g : Finset (FundamentalGroup A x),
      Subgroup.closure (g : Set (FundamentalGroup A x)) = ⊤ := by
  let C : Set A := connectedComponent x
  let : CompactSpace C := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let : LocallyPathConnectedSpace C := isOpen_connectedComponent.locallyPathConnectedSpace
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : PathConnectedSpace C := PathConnectedSpace.of_locallyPathConnectedSpace
  have hC : IsClopen C := ⟨isClosed_connectedComponent,isOpen_connectedComponent⟩
  have hSLSC' (y : C) : ∃ V : Set C, IsOpen V ∧ y ∈ V ∧ PathsHomotopicIn C V := by
    obtain ⟨V,hV,hy,hnull⟩ := hSLSC y.val
    exact ⟨Subtype.val ⁻¹' V,hV.preimage continuous_subtype_val,hy,
      pathsHomotopicIn_clopen hC hnull⟩
  obtain ⟨D⟩ := nonempty_finiteNullCover_of_compact hSLSC'
  obtain ⟨g,hg⟩ := fundamentalGroup_fg_of_finiteNullCover D ⟨x,mem_connectedComponent⟩
  exact fg_of_connected_component x g hg

private theorem exists_exhaustion_bound (R : OriginalRealization U) {C : Set (W U)}
    (hC : IsCompact C) : ∃ b, C ⊆ R.exhaustion b := by
  have hcov : C ⊆ ⋃ n, interior (R.exhaustion n : Set (W U)) := by
    intro w _
    obtain ⟨n, hn⟩ := mem_iUnion.mp (show w ∈ ⋃ n, R.exhaustion n from
      R.exhaustion.iUnion_eq.symm ▸ mem_univ w)
    exact mem_iUnion.mpr ⟨n + 1, R.exhaustion.subset_interior_succ n hn⟩
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun n => interior (R.exhaustion n))
    (fun _ => isOpen_interior) hcov
  refine ⟨s.sup id, fun w hw => ?_⟩
  obtain ⟨n, hn, hwn⟩ := mem_iUnion₂.mp (hs hw)
  exact R.exhaustion.subset (Finset.le_sup (f := id) hn) (interior_subset hwn)

/-- Uniform band control for relative π₁. A compact neat clipping just above
the source band has finite based generators and finitely many side components.
Their selected ambient homotopies fit inside one larger band. -/
theorem i4BandRelPi1Leaf_holds (R : OriginalRealization U) : I4BandRelPi1Leaf R := by
  classical
  refine ⟨0, ?_⟩
  intro m n _ X N hX hInv habove b₁ hdeep
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ (fun b => (R.inputs.lower b).trans (R.inputs.upper b))
  let Xflat := X ∩ (R.exhaustion (b₁+1) : Set (W U))
  obtain ⟨NK⟩ := neat_inter_next_exhaustion R N b₁ hdeep
  let K : Set X := {x | x.val ∈ R.exhaustion (b₁+1)}
  let s := minusSide n
  let S : Set X := {x | x.val ∈ sideSet U s}
  let B (b : ℕ) : Set X := {x | x.val ∈ band R m b}
  have hMono : Monotone B := fun _ _ le _ hx =>
    ⟨hx.1, hx.2.trans_le (hmono.monotone le)⟩
  have hAbove (x : X) : R.inputs.level m < R.function x.val := by
    have h : R.inputs.level (m+0) < R.function x.val := habove x.property
    simpa only [Nat.add_zero] using h
  have hCatch (C : Set X) (hC : IsCompact C) : ∃ b, C ⊆ B b := by
    obtain ⟨b,hb⟩ := exists_exhaustion_bound R (hC.image (continuous_subtype_val : Continuous (Subtype.val : X → W U)))
    refine ⟨b+1,fun x hx => ⟨hAbove x,?_⟩⟩
    have h := hb (mem_image_of_mem Subtype.val hx)
    rw [R.exhaustion_eq] at h
    exact (show R.function x.val ≤ R.inputs.level b from h).trans_lt (hmono (Nat.lt_succ_self b))
  let b₀ := b₁+2
  have hK : K ⊆ B b₀ := by
    intro x hx
    have h : x.val ∈ R.exhaustion (b₁+1) := hx
    rw [R.exhaustion_eq] at h
    exact ⟨hAbove x,(show R.function x.val ≤ R.inputs.level (b₁+1) from h).trans_lt
      (hmono (Nat.lt_succ_self (b₁+1)))⟩
  let eK : K ≃ₜ Xflat := {
    toFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
    invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let eS : (K ∩ S : Set X) ≃ₜ (Xflat ∩ sideSet U s : Set (W U)) := {
    toFun := fun x => ⟨x.val.val,⟨x.val.property,x.property.1⟩,x.property.2⟩
    invFun := fun x => ⟨⟨x.val,x.property.1.1⟩,x.property.1.2,x.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hKflat : IsCompact Xflat := (R.exhaustion.isCompact _).of_isClosed_subset
    (hX.inter (R.exhaustion.isCompact _).isClosed) inter_subset_right
  let : CompactSpace Xflat := isCompact_iff_compactSpace.mp hKflat
  let : CompactSpace K := eK.symm.compactSpace
  let : LocallyPathConnectedSpace Xflat := H1I2.neat_locallyPathConnected NK
  let : LocallyPathConnectedSpace K := eK.symm.isQuotientMap.locallyPathConnectedSpace
  let : CompactSpace (Xflat ∩ sideSet U s : Set (W U)) :=
    isCompact_iff_compactSpace.mp (hKflat.inter_right (isClosed_sideSet_uncond s))
  let : CompactSpace (K ∩ S : Set X) := eS.symm.compactSpace
  let : LocallyPathConnectedSpace (Xflat ∩ sideSet U s : Set (W U)) :=
    I3A.side_tail_locallyPathConnected NK s
  let : LocallyPathConnectedSpace (K ∩ S : Set X) := eS.symm.isQuotientMap.locallyPathConnectedSpace
  have hNull (x : K) : ∃ V : Set K, IsOpen V ∧ x ∈ V ∧ PathsHomotopicIn K V := by
    obtain ⟨V,hV,hx,hpath⟩ := I3C.neat_open_paths_agree NK (eK x) isOpen_univ (mem_univ (eK x))
    refine ⟨eK ⁻¹' V,hV.preimage eK.continuous,hx,?_⟩
    intro a b p q hp hq
    have hp' : range (p.map eK.continuous) ⊆ V := by
      rintro _ ⟨t,rfl⟩
      exact hp (mem_range_self t)
    have hq' : range (q.map eK.continuous) ⊆ V := by
      rintro _ ⟨t,rfl⟩
      exact hq (mem_range_self t)
    have h := (hpath.2 (p.map eK.continuous) (q.map eK.continuous) hp' hq').map
      (⟨eK.symm,eK.symm.continuous⟩ : C(Xflat,K))
    have h' := h.pathCast (eK.symm_apply_apply a).symm (eK.symm_apply_apply b).symm
    have hpeq : ((p.map eK.continuous).map eK.symm.continuous).cast
        (eK.symm_apply_apply a).symm (eK.symm_apply_apply b).symm = p :=
      Path.ext (funext fun t => eK.symm_apply_apply _)
    have hqeq : ((q.map eK.continuous).map eK.symm.continuous).cast
        (eK.symm_apply_apply a).symm (eK.symm_apply_apply b).symm = q :=
      Path.ext (funext fun t => eK.symm_apply_apply _)
    rwa [hpeq,hqeq] at h'
  have hInv3 := hInv.2.2.1 le_rfl
  have hSide : RelativePi1Zero (X ∩ sideSet U s) X inter_subset_left := by
    cases s
    · exact hInv3.1
    · exact hInv3.2
  have hRel {x y : K} (hx : x.val ∈ S) (hy : y.val ∈ S) (p : Path x y) :
      ∃ δ : Path (⟨x.val,hx⟩ : S) ⟨y.val,hy⟩,
        (p.map continuous_subtype_val).Homotopic (δ.map continuous_subtype_val) := by
    let z : C((X ∩ sideSet U s : Set (W U)),S) :=
      ⟨fun w => ⟨⟨w.val,w.property.1⟩,w.property.2⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    obtain ⟨δ,hδ⟩ := hSide ⟨x.val.val,x.val.property,hx⟩ ⟨y.val.val,y.val.property,hy⟩
      (p.map continuous_subtype_val)
    exact ⟨δ.map z.continuous,hδ⟩
  obtain ⟨b,hb,hPaths⟩ := uniform_compact_side_paths hMono hCatch hK hRel
    (based_pi1_fg_of_compact_lpc hNull)
  have hbb : b₁ ≤ b := (show b₁ ≤ b₀ by omega).trans hb
  have hB12 : band R m b₁ ⊆ band R m b := fun x hx =>
    ⟨hx.1,hx.2.trans_le (hmono.monotone hbb)⟩
  refine ⟨b,hbb,hB12,?_⟩
  intro x y γ
  let D : Set (W U) := X ∩ band R m b₁
  let intoX : C(D,X) := subMap inter_subset_left
  have hCut (w : D) : intoX w ∈ K := by
    change w.val ∈ R.exhaustion (b₁+1)
    rw [R.exhaustion_eq]
    exact (w.property.2.2.trans (hmono (Nat.lt_succ_self b₁))).le
  let k : C(D,K) := ⟨fun w => ⟨intoX w,hCut w⟩, intoX.continuous.subtype_mk hCut⟩
  let xK : K := k ⟨x.val,x.property.1⟩
  let yK : K := k ⟨y.val,y.property.1⟩
  have hxK : xK.val ∈ S := x.property.2
  have hyK : yK.val ∈ S := y.property.2
  let p : Path xK yK := γ.map k.continuous
  obtain ⟨δ,hδ⟩ := hPaths xK yK hxK hyK p
  let i : C((S ∩ B b : Set X),((X ∩ band R m b) ∩ sideSet U s : Set (W U))) :=
    ⟨fun w => ⟨w.val.val,⟨w.val.property,w.property.2⟩,w.property.1⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let j : C(B b,(X ∩ band R m b : Set (W U))) :=
    ⟨fun w => ⟨w.val.val,w.val.property,w.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  exact ⟨hB12,δ.map i.continuous,hδ.map j⟩

end Poincare4D.H1.Handle.I4S
