import H2NDisjointSupply

/-! T4(b), layer 2b: disjoint-union gluing of `A3ProductGerm`, `A3ProtectedBands`,
and `ComponentCollarData` across `disjointTriadUnion`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K ProperMorseHandleCharts B2S
open DifferentialGeometry.Topology
open CompactTriadInterface (Corner5 triadModel CollaredFace collarZero)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local instance : IsManifold fiveModel ∞ (W U) := instIsManifoldFiveModel

private theorem bands_sub_carrier {Z : RelTriad U} {G : A3ProductGerm Z} (B : A3ProtectedBands G) :
    B.low ⊆ Z.carrier ∧ B.high ⊆ Z.carrier ∧ B.side ⊆ Z.carrier := by
  have h : B.low ∪ B.high ∪ B.side ⊆ Z.carrier := by
    rw [← B.partition]; exact inter_subset_right
  exact ⟨(subset_union_left.trans subset_union_left).trans h,
    (subset_union_right.trans subset_union_left).trans h,
    subset_union_right.trans h⟩

private theorem closure_inter_open_eq {X : Type*} [TopologicalSpace X] {S O K : Set X}
    (hO : IsOpen O) (hK : K ⊆ O) : closure (S ∩ O) ∩ K = closure S ∩ K := by
  ext x
  constructor
  · exact fun hx => ⟨closure_mono inter_subset_left hx.1,hx.2⟩
  · rintro ⟨hxS,hxK⟩
    refine ⟨?_,hxK⟩
    rw [mem_closure_iff] at hxS ⊢
    intro V hV hxV
    obtain ⟨y,hyV,hyS⟩ := hxS (V ∩ O) (hV.inter hO) ⟨hxV,hK hxK⟩
    exact ⟨y,hyV.1,hyS,hyV.2⟩

private theorem dfV_congr_open {f g : W U → ℝ} {V W' : (x : W U) → TangentSpace fiveModel x}
    {O : Set (W U)} (hO : IsOpen O) {x : W U} (hx : x ∈ O)
    (hf : EqOn f g O) (hV : ∀ y ∈ O, V y = W' y) :
    dfV fiveModel f V x = dfV fiveModel g W' x := by
  unfold dfV
  have h1 : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (hO.mem_nhds hx) hf
  have hd : mfderiv fiveModel 𝓘(ℝ,ℝ) f x = mfderiv fiveModel 𝓘(ℝ,ℝ) g x := h1.mfderiv_eq
  rw [hd,hV x hx,hf hx]

private theorem integralCurveOn_congr_open {γ : ℝ → W U}
    {V W' : (x : W U) → TangentSpace fiveModel x} {s : Set ℝ} {O : Set (W U)}
    (hγ : IsMIntegralCurveOn (I := fiveModel) γ V s)
    (hO : MapsTo γ s O) (hV : ∀ y ∈ O, V y = W' y) :
    IsMIntegralCurveOn (I := fiveModel) γ W' s := by
  intro t ht
  have h := hγ t ht
  rwa [hV (γ t) (hO ht)] at h

private theorem smul_add_fiveField_smooth {φ : W U → ℝ}
    (hφ : ContMDiff nativeModel 𝓘(ℝ) ∞ φ)
    {V₁ V₂ : (x : W U) → TangentSpace fiveModel x}
    (hV₁ : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5 → ℝ)) ∞
      (fun x => (⟨x,V₁ x⟩ : TangentBundle fiveModel (W U))))
    (hV₂ : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5 → ℝ)) ∞
      (fun x => (⟨x,V₂ x⟩ : TangentBundle fiveModel (W U)))) :
    ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5 → ℝ)) ∞
      (fun x => (⟨x,φ x • V₁ x + (1 - φ x) • V₂ x⟩ : TangentBundle fiveModel (W U))) := by
  have hφ₅ : ContMDiff fiveModel 𝓘(ℝ) ∞ φ :=
    (fiveCoordinates.contMDiff_transContinuousLinearEquiv_left (I := nativeModel)).mpr hφ
  let s₁ : ContMDiffSection fiveModel (Fin 5 → ℝ) ∞ (TangentSpace fiveModel) := ⟨V₁,hV₁⟩
  let s₂ : ContMDiffSection fiveModel (Fin 5 → ℝ) ∞ (TangentSpace fiveModel) := ⟨V₂,hV₂⟩
  let f₁ : ContMDiffMap fiveModel 𝓘(ℝ) (W U) ℝ ∞ := ⟨φ,hφ₅⟩
  let f₂ : ContMDiffMap fiveModel 𝓘(ℝ) (W U) ℝ ∞ := ⟨fun x => 1 - φ x,contMDiff_const.sub hφ₅⟩
  exact (f₁ • s₁ + f₂ • s₂).contMDiff

/-- Disjoint-union gluing of `ComponentCollarData` across `disjointTriadUnion`,
recording exact height and band preservation on each summand. -/
theorem ComponentCollarData.disjointUnion_exists (seed : OriginalRealization U) {A B : RelTriad U}
    (hd : Disjoint A.carrier B.carrier) (CA : ComponentCollarData A) (CB : ComponentCollarData B) :
    ∃ C : ComponentCollarData (disjointTriadUnion A B hd),
      EqOn C.germ.height CA.germ.height A.carrier ∧
      EqOn C.germ.height CB.germ.height B.carrier ∧
      C.bands.side = CA.bands.side ∪ CB.bands.side ∧
      C.bands.δ = max CA.bands.δ CB.bands.δ := by
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  have hSep : ∃ KA KB : Set (W U), IsCompact KA ∧ IsCompact KB ∧
      A.carrier ⊆ interior KA ∧ B.carrier ⊆ interior KB ∧ Disjoint KA KB := by
    obtain ⟨KA,hKA,hAi,hAB⟩ := exists_compact_between A.compact B.compact.isClosed.isOpen_compl
      (fun x hx hb => disjoint_left.1 hd hx hb)
    obtain ⟨KB,hKB,hBi,hBA⟩ := exists_compact_between B.compact hKA.isClosed.isOpen_compl
      (fun x hx ha => hAB ha hx)
    exact ⟨KA,KB,hKA,hKB,hAi,hBi,disjoint_left.2 fun x ha hb => hBA hb ha⟩
  let KA := Classical.choose hSep
  let KB := Classical.choose (Classical.choose_spec hSep)
  have hS := Classical.choose_spec (Classical.choose_spec hSep)
  have hKA : IsCompact KA := hS.1
  have hKB : IsCompact KB := hS.2.1
  have hAi : A.carrier ⊆ interior KA := hS.2.2.1
  have hBi : B.carrier ⊆ interior KB := hS.2.2.2.1
  have hKAB : Disjoint KA KB := hS.2.2.2.2
  have hCut := smooth_cutoff_on_W seed hKA.isClosed hKB.isClosed hKAB
  let φ := Classical.choose hCut
  have hφs := Classical.choose_spec hCut
  have hφ_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ φ := hφs.1
  have hφ_A : ∀ x ∈ KA, φ x = 1 := hφs.2.2.1
  have hφ_B : ∀ x ∈ KB, φ x = 0 := hφs.2.2.2
  let h : W U → ℝ := fun x => φ x * CA.germ.height x + (1 - φ x) * CB.germ.height x
  let V : (x : W U) → TangentSpace fiveModel x := fun x => φ x • CA.germ.V x + (1 - φ x) • CB.germ.V x
  have hhA : EqOn h CA.germ.height (interior KA) := fun x hx => by
    simp [h,hφ_A x (interior_subset hx)]
  have hhB : EqOn h CB.germ.height (interior KB) := fun x hx => by
    simp [h,hφ_B x (interior_subset hx)]
  have hVA : ∀ x ∈ interior KA, V x = CA.germ.V x := fun x hx => by
    simp [V,hφ_A x (interior_subset hx)]
  have hVB : ∀ x ∈ interior KB, V x = CB.germ.V x := fun x hx => by
    simp [V,hφ_B x (interior_subset hx)]
  let G : A3ProductGerm (disjointTriadUnion A B hd) :=
    { height := h
      smooth := (hφ_sm.mul CA.germ.smooth).add ((contMDiff_const.sub hφ_sm).mul CB.germ.smooth)
      height_range := by
        rintro x (hx | hx)
        · rw [hhA (hAi hx)]; exact CA.germ.height_range x hx
        · rw [hhB (hBi hx)]; exact CB.germ.height_range x hx
      height_low := by
        rintro x (hx | hx)
        · rw [hhA (hAi (A.lower_in hx))]; exact CA.germ.height_low x hx
        · rw [hhB (hBi (B.lower_in hx))]; exact CB.germ.height_low x hx
      height_high := by
        rintro x (hx | hx)
        · rw [hhA (hAi (A.upper_in hx))]; exact CA.germ.height_high x hx
        · rw [hhB (hBi (B.upper_in hx))]; exact CB.germ.height_high x hx
      height_side := by
        intro x
        let e := unionHomeo A.side_compact B.side_compact (hd.mono A.side_in B.side_in)
        obtain ⟨z,rfl⟩ := e.surjective x
        cases z with
        | inl y =>
          have hsc : ((disjointTriadUnion A B hd).side_chart (e (Sum.inl y))).2 = (A.side_chart y).2 := by
            change (sumSide A B hd (e (Sum.inl y))).2 = (A.side_chart y).2
            unfold sumSide; dsimp [e]; rw [Homeomorph.symm_apply_apply]; rfl
          rw [hsc,unionHomeo_inl_val,hhA (hAi (A.side_in y.property))]
          exact CA.germ.height_side y
        | inr y =>
          have hsc : ((disjointTriadUnion A B hd).side_chart (e (Sum.inr y))).2 = (B.side_chart y).2 := by
            change (sumSide A B hd (e (Sum.inr y))).2 = (B.side_chart y).2
            unfold sumSide; dsimp [e]; rw [Homeomorph.symm_apply_apply]; rfl
          rw [hsc,unionHomeo_inr_val,hhB (hBi (B.side_in y.property))]
          exact CB.germ.height_side y
      V := V
      V_smooth := smul_add_fiveField_smooth hφ_sm CA.germ.V_smooth CB.germ.V_smooth
      tangent := by
        rintro x ⟨(hs | hs),hn⟩
        · have hnA : x ∉ A.lower ∪ A.upper := fun hx => hn (hx.imp Or.inl Or.inl)
          obtain ⟨c,hcs,hc0,⟨ε,hε,hcsid⟩,hcv⟩ := CA.germ.tangent x ⟨hs,hnA⟩
          exact ⟨c,hcs,hc0,⟨ε,hε,fun t ht => Or.inl (hcsid t ht)⟩,hcv.trans (hVA x (hAi (A.side_in hs))).symm⟩
        · have hnB : x ∉ B.lower ∪ B.upper := fun hx => hn (hx.imp Or.inr Or.inr)
          obtain ⟨c,hcs,hc0,⟨ε,hε,hcsid⟩,hcv⟩ := CB.germ.tangent x ⟨hs,hnB⟩
          exact ⟨c,hcs,hc0,⟨ε,hε,fun t ht => Or.inr (hcsid t ht)⟩,hcv.trans (hVB x (hBi (B.side_in hs))).symm⟩ }
  obtain ⟨hAl,hAh,hAs⟩ := bands_sub_carrier CA.bands
  obtain ⟨hBl,hBh,hBs⟩ := bands_sub_carrier CB.bands
  let nearA : Set (W U) := (CA.bands.near : Set (W U)) ∩ interior KA
  let nearB : Set (W U) := (CB.bands.near : Set (W U)) ∩ interior KB
  let near : Opens (W U) :=
    ⟨nearA ∪ nearB,(CA.bands.near.isOpen.inter isOpen_interior).union
      (CB.bands.near.isOpen.inter isOpen_interior)⟩
  have hclA_disjB : Disjoint (closure nearA) B.carrier :=
    (hKAB.mono_left (closure_minimal (inter_subset_right.trans interior_subset) hKA.isClosed)).mono_right
      (hBi.trans interior_subset)
  have hclB_disjA : Disjoint (closure nearB) A.carrier :=
    (hKAB.symm.mono_left (closure_minimal (inter_subset_right.trans interior_subset) hKB.isClosed)).mono_right
      (hAi.trans interior_subset)
  let Bnds : A3ProtectedBands G :=
    { near := near
      marked_in := by
        rintro x (hx | hx)
        · exact Or.inl ⟨CA.bands.marked_in hx,hAi (boundary_in_carrier A hx)⟩
        · exact Or.inr ⟨CB.bands.marked_in hx,hBi (boundary_in_carrier B hx)⟩
      frontier_marked := union_frontier_marked hd CA.bands.frontier_marked CB.bands.frontier_marked
      δ := max CA.bands.δ CB.bands.δ
      δ_pos := lt_max_of_lt_left CA.bands.δ_pos
      δ_lt_half := max_lt CA.bands.δ_lt_half CB.bands.δ_lt_half
      low := CA.bands.low ∪ CB.bands.low
      high := CA.bands.high ∪ CB.bands.high
      side := CA.bands.side ∪ CB.bands.side
      partition := by
        change closure (nearA ∪ nearB) ∩ (A.carrier ∪ B.carrier) = _
        rw [closure_union,inter_union_distrib_left,union_inter_distrib_right,union_inter_distrib_right,
          hclB_disjA.inter_eq,hclA_disjB.inter_eq,union_empty,empty_union,
          closure_inter_open_eq isOpen_interior hAi,closure_inter_open_eq isOpen_interior hBi,
          CA.bands.partition,CB.bands.partition]
        ext x; simp only [mem_union]; tauto
      low_height := by
        rintro x (hx | hx)
        · change h x ≤ _; rw [hhA (hAi (hAl hx))]; exact (CA.bands.low_height x hx).trans (le_max_left _ _)
        · change h x ≤ _; rw [hhB (hBi (hBl hx))]; exact (CB.bands.low_height x hx).trans (le_max_right _ _)
      high_height := by
        rintro x (hx | hx)
        · change 1 - max CA.bands.δ CB.bands.δ ≤ h x; rw [hhA (hAi (hAh hx))]
          linarith [CA.bands.high_height x hx,le_max_left CA.bands.δ CB.bands.δ]
        · change 1 - max CA.bands.δ CB.bands.δ ≤ h x; rw [hhB (hBi (hBh hx))]
          linarith [CB.bands.high_height x hx,le_max_right CA.bands.δ CB.bands.δ]
      low_descent := by
        rintro x (hx | hx)
        · rw [dfV_congr_open isOpen_interior (hAi (hAl hx)) hhA hVA]; exact CA.bands.low_descent x hx
        · rw [dfV_congr_open isOpen_interior (hBi (hBl hx)) hhB hVB]; exact CB.bands.low_descent x hx
      high_descent := by
        rintro x (hx | hx)
        · rw [dfV_congr_open isOpen_interior (hAi (hAh hx)) hhA hVA]; exact CA.bands.high_descent x hx
        · rw [dfV_congr_open isOpen_interior (hBi (hBh hx)) hhB hVB]; exact CB.bands.high_descent x hx
      side_unit := by
        rintro x (hx | hx)
        · rw [dfV_congr_open isOpen_interior (hAi (hAs hx)) hhA hVA]; exact CA.bands.side_unit x hx
        · rw [dfV_congr_open isOpen_interior (hBi (hBs hx)) hhB hVB]; exact CB.bands.side_unit x hx
      low_fiber := by
        rintro x (hx | hx)
        · obtain ⟨T,hT,line,h0,hlow,hmap,hic⟩ := CA.bands.low_fiber x hx
          exact ⟨T,hT,line,h0,Or.inl hlow,hmap.mono_right subset_union_left,
            integralCurveOn_congr_open hic (hmap.mono_right (hAl.trans hAi)) (fun y hy => (hVA y hy).symm)⟩
        · obtain ⟨T,hT,line,h0,hlow,hmap,hic⟩ := CB.bands.low_fiber x hx
          exact ⟨T,hT,line,h0,Or.inr hlow,hmap.mono_right subset_union_right,
            integralCurveOn_congr_open hic (hmap.mono_right (hBl.trans hBi)) (fun y hy => (hVB y hy).symm)⟩
      high_fiber := by
        rintro x (hx | hx)
        · obtain ⟨T,hT,line,h0,hhi,hmap,hic⟩ := CA.bands.high_fiber x hx
          exact ⟨T,hT,line,h0,Or.inl hhi,hmap.mono_right subset_union_left,
            integralCurveOn_congr_open hic (hmap.mono_right (hAh.trans hAi)) (fun y hy => (hVA y hy).symm)⟩
        · obtain ⟨T,hT,line,h0,hhi,hmap,hic⟩ := CB.bands.high_fiber x hx
          exact ⟨T,hT,line,h0,Or.inr hhi,hmap.mono_right subset_union_right,
            integralCurveOn_congr_open hic (hmap.mono_right (hBh.trans hBi)) (fun y hy => (hVB y hy).symm)⟩
      side_fiber := by
        rintro x (hx | hx)
        · obtain ⟨line,h0,hmap,hic,hht⟩ := CA.bands.side_fiber x hx
          have hxA : G.height x = CA.germ.height x := hhA (hAi (hAs hx))
          refine ⟨line,h0,?_,?_,?_⟩
          · rw [hxA]; exact hmap.mono_right subset_union_left
          · rw [hxA]; exact integralCurveOn_congr_open hic (hmap.mono_right (hAs.trans hAi))
              (fun y hy => (hVA y hy).symm)
          · intro t ht; rw [hxA] at ht ⊢
            change h (line t) = _
            rw [hhA (hAi (hAs (hmap ht)))]; exact hht t ht
        · obtain ⟨line,h0,hmap,hic,hht⟩ := CB.bands.side_fiber x hx
          have hxB : G.height x = CB.germ.height x := hhB (hBi (hBs hx))
          refine ⟨line,h0,?_,?_,?_⟩
          · rw [hxB]; exact hmap.mono_right subset_union_right
          · rw [hxB]; exact integralCurveOn_congr_open hic (hmap.mono_right (hBs.trans hBi))
              (fun y hy => (hVB y hy).symm)
          · intro t ht; rw [hxB] at ht ⊢
            change h (line t) = _
            rw [hhB (hBi (hBs (hmap ht)))]; exact hht t ht }
  exact ⟨⟨sumCorneredPiece A.compact B.compact hd CA.piece CB.piece,
    sumCollaredFace A.compact B.compact A.lower_compact B.lower_compact hd A.lower_in B.lower_in
      CA.piece CB.piece CA.lower CB.lower,
    sumCollaredFace A.compact B.compact A.upper_compact B.upper_compact hd A.upper_in B.upper_in
      CA.piece CB.piece CA.upper CB.upper,
    sumCollaredFace A.compact B.compact A.side_compact B.side_compact hd A.side_in B.side_in
      CA.piece CB.piece CA.side CB.side,
    G,Bnds⟩,hhA.mono hAi,hhB.mono hBi,rfl,rfl⟩

def ComponentCollarData.disjointUnion (seed : OriginalRealization U) {A B : RelTriad U}
    (hd : Disjoint A.carrier B.carrier) (CA : ComponentCollarData A) (CB : ComponentCollarData B) :
    ComponentCollarData (disjointTriadUnion A B hd) :=
  (ComponentCollarData.disjointUnion_exists seed hd CA CB).choose

theorem ComponentCollarData.disjointUnion_height_left (seed : OriginalRealization U) {A B : RelTriad U}
    (hd : Disjoint A.carrier B.carrier) (CA : ComponentCollarData A) (CB : ComponentCollarData B) :
    EqOn (CA.disjointUnion seed hd CB).germ.height CA.germ.height A.carrier :=
  (ComponentCollarData.disjointUnion_exists seed hd CA CB).choose_spec.1

theorem ComponentCollarData.disjointUnion_height_right (seed : OriginalRealization U) {A B : RelTriad U}
    (hd : Disjoint A.carrier B.carrier) (CA : ComponentCollarData A) (CB : ComponentCollarData B) :
    EqOn (CA.disjointUnion seed hd CB).germ.height CB.germ.height B.carrier :=
  (ComponentCollarData.disjointUnion_exists seed hd CA CB).choose_spec.2.1

theorem ComponentCollarData.disjointUnion_side (seed : OriginalRealization U) {A B : RelTriad U}
    (hd : Disjoint A.carrier B.carrier) (CA : ComponentCollarData A) (CB : ComponentCollarData B) :
    (CA.disjointUnion seed hd CB).bands.side = CA.bands.side ∪ CB.bands.side :=
  (ComponentCollarData.disjointUnion_exists seed hd CA CB).choose_spec.2.2.1

end Poincare4D.H2N
