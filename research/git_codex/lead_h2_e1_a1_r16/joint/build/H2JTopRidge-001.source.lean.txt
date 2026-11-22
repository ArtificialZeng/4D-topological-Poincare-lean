import H2JTopDepth
import H2JSliceField

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance widthTwo_lt : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩

def topSlice (U : Opens P) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4) (p : U) : W U :=
  topStrip U (p,⟨4*b,by constructor <;> linarith⟩)

theorem topSlice_level {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4) (p : U) :
    level U (topSlice U hb hb' p) = 1-b/2 := by change 1-4*b/8 = 1-b/2; ring

theorem topSlice_smooth {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4) :
    ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ (topSlice U hb hb') :=
  (topStrip_smooth U).comp (contMDiff_id.prodMk contMDiff_const)

theorem topSlice_read {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4) (p : U) :
    topPreimage b (topSlice U hb hb' p) = top (U : Set P) p := by
  have hU : (topSlice U hb hb' p).val.1 ∈ U := p.property
  unfold topPreimage
  rw [dite_eq_left hU]
  have h := topSlice_level hb hb' p
  have hv : 2*level U (topSlice U hb hb' p)-1+b = 1 := by linarith
  apply Subtype.ext
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change ((projIcc 0 1 zero_le_one (2*level U (topSlice U hb hb' p)-1+b) : unitInterval):ℝ) = 1
  rw [hv]
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩))

def pushedTopRidge (O : AnchoredOutput seed) (i n : ℕ) : Set (W U) :=
  topSlice U (canonicalFit O i).b_pos (canonicalFit O i).b_le ''
    top (U : Set P) ⁻¹' frontier (O.ends.raw.tail n)

theorem pushedTopRidge_compact (O : AnchoredOutput seed) (i n : ℕ) :
    IsCompact (pushedTopRidge O i n) := by
  have hfront : IsCompact (frontier (O.ends.raw.tail n)) := by
    apply (tail_shell_compact O 0 n).of_isClosed_subset isClosed_frontier
    intro _ hx
    exact ⟨by rw [O.ends.raw.zero]; trivial,hx.2⟩
  exact (seed.top_proper.isCompact_preimage hfront).image
    (topSlice_smooth (U := U) (canonicalFit O i).b_pos (canonicalFit O i).b_le).continuous

theorem pushedTopRidge_nonempty (O : AnchoredOutput seed) (i : ℕ) {n : ℕ} (hn : 0 < n) :
    (pushedTopRidge O i n).Nonempty := by
  obtain ⟨x,hx,hb⟩ := positive_frontier_meets_side O .top hn
  obtain ⟨p,rfl⟩ := (show x ∈ range (top (U : Set P)) from hb)
  exact ⟨_,p,hx,rfl⟩

private theorem upperFieldArea_open (f g : W U → ℝ) :
    IsOpen {x | LocalInwardFields f g {x}} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨A,hA,V,hV,hreads⟩ := hx x rfl
  refine Filter.mem_of_superset (interior_mem_nhds.2 hA) ?_
  intro y hy z hz
  have hz' : z = y := hz
  subst z
  exact ⟨A,mem_interior_iff_mem_nhds.1 hy,V,hV,hreads⟩

/-- The actual global simultaneous field on a cap-backed positive top
ridge, for any compact collar clearance around the whole ridge. -/
theorem actualTopField (O : AnchoredOutput seed) (i n : ℕ)
    {C : Set (W U)} (hC : IsCompact C) (hcap : C ⊆ backedByCap U)
    (hrC : pushedTopRidge O i n ⊆ interior C) :
    let b := (canonicalFit O i).b
    let g := pushedInwardDepth O i .top
    ∃ (f : W U → ℝ) (V : NativeField U) (K R : Set (W U)),
      ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f ∧
      EqOn f ((a3TailDepth O n).value ∘ topPreimage b) (C ∩ topReadBand b) ∧
      ContMDiff nativeModel nativeModel.tangent ∞ (fun x => (⟨x,V x⟩ : TangentBundle nativeModel (W U))) ∧
      tsupport V ⊆ C ∧ IsCompact (tsupport V) ∧
      IsCompact K ∧ IsOpen R ∧ K ⊆ R ∧ R ⊆ interior C ∧
      pushedTopRidge O i n ⊆ interior K ∧
      (∀ x ∈ C, (f x,g x) = (0,0) ↔ x ∈ pushedTopRidge O i n) ∧
      (∀ x ∈ R, V x ∈ inwardDirections f g x) := by
  let D := canonicalFit O i
  let b := D.b
  let g := pushedInwardDepth O i .top
  let j := topSlice U D.b_pos D.b_le
  let r := pushedTopRidge O i n
  let d := a3TailDepth O n
  have hband : C ∩ topReadBand b = C ∩ level U ⁻¹' Icc (1-3*b/4) (1-b/2) := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hcap h.1,h.2⟩⟩
  have hclosed : IsClosed (C ∩ topReadBand b) := by
    rw [hband]
    exact hC.isClosed.inter (isClosed_Icc.preimage (continuous_level U))
  obtain ⟨f,hfs,hread⟩ := smooth_top_read_on_closed seed D.b_pos D.b_le d.smooth hclosed inter_subset_right
  have hlev (p : U) : level U (j p) = 1-b/2 := topSlice_level D.b_pos D.b_le p
  have hsBand (p : U) : j p ∈ topReadBand b := by
    refine ⟨p.property,?_⟩
    change level U (j p) ∈ Icc (1-3*b/4) (1-b/2)
    rw [hlev]
    exact ⟨by linarith [D.b_pos],le_rfl⟩
  have hz (x : W U) : d.value x = 0 ↔ x ∈ frontier (O.ends.raw.tail n) := by
    constructor
    · intro h
      exact ⟨subset_closure ((d.tail_iff x).2 h.ge),fun hx => by
        have hp := (d.interior_iff x).1 hx
        linarith⟩
    · intro h
      exact le_antisymm (le_of_not_gt (fun hx => h.2 ((d.interior_iff x).2 hx)))
        ((d.tail_iff x).1 ((O.ends.raw.closed n).frontier_subset h))
  have hsread (p : U) (hp : j p ∈ C) : f (j p) = d.value (top (U : Set P) p) :=
    (hread ⟨hp,hsBand p⟩).trans (congrArg d.value (topSlice_read D.b_pos D.b_le p))
  let G := {x : W U | LocalInwardFields f g {x}}
  have hGo : IsOpen G := upperFieldArea_open f g
  have hrG : r ⊆ G := by
    rintro x ⟨p,hp,rfl⟩
    have hpC : j p ∈ interior C := hrC ⟨p,hp,rfl⟩
    have hnear : ∀ᶠ q in 𝓝 p, j q ∈ C := Filter.mem_of_superset
      ((topSlice_smooth (U := U) D.b_pos D.b_le).continuous.continuousAt (isOpen_interior.mem_nhds hpC)) (fun q h => show j q ∈ C from interior_subset (show j q ∈ interior C from h))
    have heq : f ∘ j =ᶠ[𝓝 p] fun q : U => d.value (top (U : Set P) q) := by
      filter_upwards [hnear] with q hq
      exact hsread q hq
    have hreg : ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (f ∘ j) p := by
      intro h0
      apply d.top_regular p ((hz _).2 hp)
      have h₁ : mvfderiv 𝓘(ℝ,Euclidean4) (f ∘ j) p =
          mvfderiv 𝓘(ℝ,Euclidean4) (fun q : U => d.value (top (U : Set P) q)) p := by
        apply ContinuousLinearMap.ext
        intro v
        exact congrArg (fun L : Euclidean4 →L[ℝ] ℝ => L v)
          (heq.mfderiv_eq (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓘(ℝ)))
      exact h₁.symm.trans h0
    exact local_from_upper_slice hfs j (topSlice_smooth D.b_pos D.b_le)
      ⟨by linarith [D.b_le],by linarith [D.b_pos]⟩ hlev p hreg
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  have hrc := pushedTopRidge_compact O i n
  obtain ⟨L,hLc,hrL,hLG⟩ := exists_compact_between hrc (hGo.inter isOpen_interior)
    (fun x hx => ⟨hrG hx,hrC hx⟩)
  obtain ⟨K,hKc,hrK,hKL⟩ := exists_compact_between hrc isOpen_interior hrL
  have hloc : LocalInwardFields f g L := by
    intro x hx
    have h : LocalInwardFields f g {x} := (hLG hx).1
    exact h x rfl
  obtain ⟨V,hVs,hVC,hVcmp,hVread⟩ := inwardField_of_local seed hLc.isClosed isOpen_interior hC
    (hLG.trans inter_subset_right) interior_subset hloc
  refine ⟨f,V,K,interior L,hfs,hread,hVs,hVC,hVcmp,hKc,isOpen_interior,hKL,
    interior_subset.trans (hLG.trans inter_subset_right),hrK,?_,fun x hx => hVread x (interior_subset hx)⟩
  intro x hxC
  constructor
  · intro hx
    have hxg : level U x = 1-b/2 := (sub_eq_zero.mp (congrArg Prod.snd hx)).symm
    let p : U := ⟨x.val.1,hcap hxC⟩
    have he : j p = x := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      apply Subtype.ext
      change level U (j p) = level U x
      rw [hlev,hxg]
    have hf0 : f (j p) = 0 := he.symm ▸ congrArg Prod.fst hx
    rw [hsread p (he.symm ▸ hxC)] at hf0
    exact ⟨p,(hz _).1 hf0,he⟩
  · rintro ⟨p,hp,rfl⟩
    apply Prod.ext
    · change f (j p) = 0
      rw [hsread p hxC]
      exact (hz _).2 hp
    · change 1-b/2-level U (j p) = 0
      rw [hlev,sub_self]

end Poincare4D.H2J
