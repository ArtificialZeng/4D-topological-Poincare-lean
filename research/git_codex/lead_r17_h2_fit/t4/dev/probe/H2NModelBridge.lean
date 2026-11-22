import H2NWallChartsR2
import A3RProtectedBands
import H2JNativeFlow
import H2KJointFrontier
import H2KJointSeeds
import B2CSanityR2

/-! T4(b), layer 1: bridge between `nativeModel` and `fiveModel` using the
accepted `B2S.modelChange` / `B2S.toFiveField`, smooth cutoff functions on `W U`,
and frontier/resident/seed ports on `jointLayoutR2`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K ProperMorseHandleCharts B2S
open DifferentialGeometry.Topology NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local instance instIsManifoldFiveModel : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

theorem contMDiff_native_to_five {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → W U}
    (hf : ContMDiff I nativeModel ∞ f) : ContMDiff I fiveModel ∞ f :=
  (modelChange U).contMDiff.comp hf

theorem toFiveField_smooth (V : NativeField U)
    (hV : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle nativeModel (W U)))) :
    ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5 → ℝ)) ∞
      (fun x => (⟨x,toFiveField V x⟩ : TangentBundle fiveModel (W U))) := by
  have htan : ContMDiff nativeModel fiveModel.tangent ∞
      (fun x => (⟨x,toFiveField V x⟩ : TangentBundle fiveModel (W U))) :=
    ((modelChange U).contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hV
  exact (fiveCoordinates.contMDiff_transContinuousLinearEquiv_left (I := nativeModel)).mpr htan

theorem dfV_toFiveField {f : W U → ℝ} (hf : ContMDiff nativeModel 𝓘(ℝ) ∞ f)
    (V : NativeField U) (x : W U) :
    dfV fiveModel f (toFiveField V) x = mvfderiv nativeModel f x (V x) :=
  toFiveField_rate f hf V x

theorem mfderiv_toFiveField {f : ℝ → W U} {t : ℝ} {V : NativeField U}
    (hf : MDifferentiableAt 𝓘(ℝ) nativeModel f t)
    (hv : mfderiv 𝓘(ℝ) nativeModel f t 1 = V (f t)) :
    mfderiv 𝓘(ℝ) fiveModel f t 1 = toFiveField V (f t) := by
  have hmc := ((modelChange U).contMDiff (f t)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp t hmc hf
  change mfderiv 𝓘(ℝ) fiveModel (modelChange U ∘ f) t = _ at hcomp
  have h1 := congrArg (fun L : ℝ →L[ℝ] (Fin 5 → ℝ) => L 1) hcomp
  change mfderiv 𝓘(ℝ) fiveModel f t 1 =
    mfderiv nativeModel fiveModel (modelChange U) (f t) (mfderiv 𝓘(ℝ) nativeModel f t 1) at h1
  rw [h1,hv]
  rfl

theorem integralCurveOn_toFiveField {γ : ℝ → W U} {V : NativeField U} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn (I := nativeModel) γ V s) :
    IsMIntegralCurveOn (I := fiveModel) γ (toFiveField V) s := by
  intro t ht
  have hmc := ((modelChange U).contMDiff (γ t)).mdifferentiableAt (by simp)
  have hcomp := hmc.hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)
  refine hcomp.congr_mfderiv ?_
  ext
  change mfderiv nativeModel fiveModel (modelChange U) (γ t) ((1:ℝ) • V (γ t)) =
    (1:ℝ) • toFiveField V (γ t)
  rw [one_smul,one_smul]
  rfl

theorem integralCurve_toFiveFieldOn {γ : ℝ → W U} {V : NativeField U} (s : Set ℝ)
    (hγ : IsMIntegralCurve (I := nativeModel) γ V) :
    IsMIntegralCurveOn (I := fiveModel) γ (toFiveField V) s :=
  integralCurveOn_toFiveField (hγ.isMIntegralCurveOn s)

/-- Smooth cutoff function on `W U`: 1 on closed `KA`, 0 on disjoint closed `KB`, values in `[0, 1]`. -/
theorem smooth_cutoff_on_W (seed : OriginalRealization U) {KA KB : Set (W U)}
    (hKA : IsClosed KA) (hKB : IsClosed KB) (hd : Disjoint KA KB) :
    ∃ φ : W U → ℝ, ContMDiff nativeModel 𝓘(ℝ) ∞ φ ∧
      (∀ x, φ x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ KA, φ x = 1) ∧ (∀ x ∈ KB, φ x = 0) := by
  classical
  let : SigmaCompactSpace (W U) := SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨seed.original_exhaustion,seed.original_exhaustion.isCompact,seed.original_exhaustion.iUnion_eq'⟩
  let T (x : W U) : Set ℝ := if x ∈ KA then {1} else if x ∈ KB then {0} else Icc 0 1
  have hconv (x : W U) : Convex ℝ (T x) := by
    by_cases ha : x ∈ KA
    · simp [T,ha]
    · by_cases hb : x ∈ KB
      · simp [T,ha,hb]
      · simp [T,ha,hb,convex_Icc]
  have hloc (x : W U) : ∃ V ∈ 𝓝 x, ∃ g : W U → ℝ,
      ContMDiffOn nativeModel 𝓘(ℝ) ∞ g V ∧ ∀ y ∈ V, g y ∈ T y := by
    by_cases ha : x ∈ KA
    · refine ⟨KBᶜ,hKB.isOpen_compl.mem_nhds (fun hb => disjoint_left.1 hd ha hb),
        fun _ => 1,contMDiffOn_const,fun y hy => ?_⟩
      change y ∉ KB at hy
      by_cases hya : y ∈ KA <;> simp [T,hya,hy]
    · refine ⟨KAᶜ,hKA.isOpen_compl.mem_nhds ha,fun _ => 0,contMDiffOn_const,fun y hy => ?_⟩
      change y ∉ KA at hy
      by_cases hyb : y ∈ KB <;> simp [T,hy,hyb]
  obtain ⟨φ,hφ⟩ := exists_contMDiffMap_forall_mem_convex_of_local nativeModel hconv hloc
  refine ⟨φ,φ.contMDiff,fun x => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · have h := hφ x
    by_cases ha : x ∈ KA
    · rw [show φ x = 1 by simpa [T,ha] using h]; norm_num
    · by_cases hb : x ∈ KB
      · rw [show φ x = 0 by simpa [T,ha,hb] using h]; norm_num
      · simpa [T,ha,hb] using h
  · simpa [T,hx] using hφ x
  · have hna : x ∉ KA := fun ha => disjoint_left.1 hd ha hx
    simpa [T,hna,hx] using hφ x

/-- Port of `frontier_slab_marked` to any fit family. -/
theorem frontier_slab_markedOf {O : AnchoredOutput seed} (D : FitFamily O) (i : ℕ) (j : SlabRole) :
    frontier (slabTriadOf D i j).carrier ⊆ (slabTriadOf D i j).boundary := by
  intro x hx
  obtain ⟨⟨p,a⟩,⟨hp,ha⟩,rfl⟩ := (slabTriadOf D i j).compact.isClosed.frontier_subset hx
  rw [(slabTriadOf D i j).boundary_eq]
  by_cases h₀ : a = collarZero
  · exact Or.inl (Or.inl ⟨(p,a),⟨hp,h₀⟩,rfl⟩)
  by_cases h₁ : a = shortDepth O i
  · exact Or.inr ⟨(p,a),⟨hp,h₁⟩,rfl⟩
  by_cases hpi : p ∈ interior (baseOf D i j)
  · exfalso; apply hx.2
    let S := interior (baseOf D i j) ×ˢ Ioo collarZero (shortDepth O i)
    have ho : IsOpen ((boundaryCollar U).map '' S) :=
      collar_open_image_shallow (isOpen_interior.prod isOpen_Ioo) (fun z hz => by
        have h : (z.2:ℝ) < (shortDepth O i:ℝ) := hz.2.2
        change (z.2:ℝ) < 2*squeezeScale O i at h
        linarith [squeezeScale_le O i])
    have hsub : (boundaryCollar U).map '' S ⊆ (slabTriadOf D i j).carrier :=
      image_mono (fun _ h => ⟨interior_subset h.1,Ioo_subset_Icc_self h.2⟩)
    exact (interior_maximal hsub ho)
      ⟨(p,a),⟨hpi,lt_of_le_of_ne ha.1 (Ne.symm h₀),lt_of_le_of_ne ha.2 h₁⟩,rfl⟩
  · exact Or.inl (Or.inr ⟨(p,a),⟨⟨subset_closure hp,hpi⟩,ha⟩,rfl⟩)

/-- Frontier coverage on `jointLayoutR2`. -/
theorem joint_frontier_markedR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    frontier ((jointLayoutR2 O B X).Yplus i).carrier ⊆ ((jointLayoutR2 O B X).Yplus i).boundary ∧
      frontier ((jointLayoutR2 O B X).Qplus i).carrier ⊆ ((jointLayoutR2 O B X).Qplus i).boundary := by
  let D := designedFitR2 O
  have himg (T : RelTriad U) (hT : frontier T.carrier ⊆ T.boundary) :
      frontier (markImage (rawMotionAt O i) T).carrier ⊆ (markImage (rawMotionAt O i) T).boundary := by
    let M := rawMotionAt O i
    have hop : IsOpenMap M.finish := rawMotionAt_open O i 1
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (markImage M T).compact.isClosed.frontier_subset hx
    refine mem_image_of_mem _ (hT ⟨subset_closure hy,fun hi => hx.2 ?_⟩)
    exact (interior_maximal (image_mono interior_subset) (hop _ isOpen_interior)) (mem_image_of_mem _ hi)
  exact ⟨union_frontier_marked _ (himg _ (yRaw_frontier_marked O i))
      (union_frontier_marked _ (frontier_slab_markedOf D i .yAway) (frontier_slab_markedOf D i .yToward)),
    union_frontier_marked _ (himg _ (qRaw_frontier_marked O i))
      (union_frontier_marked _ (frontier_slab_markedOf D i .qAway) (frontier_slab_markedOf D i .qToward))⟩

/-- Side residents on `jointLayoutR2`. -/
theorem joint_side_residentsR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    ((jointLayoutR2 O B X).Yplus i).side.Nonempty ∧
      ((jointLayoutR2 O B X).Qplus i).side.Nonempty := by
  obtain ⟨⟨x,⟨p,hp,a,ha,hx⟩,_⟩,⟨y,⟨q,hq,b,hb,hy⟩,_⟩⟩ :=
    joint_slab_wall_residentsOf (designedFitR2 O) B X i
  exact ⟨⟨x.val,Or.inr (Or.inr ⟨(p,a),⟨hp,ha⟩,hx.symm⟩)⟩,
    ⟨y.val,Or.inr (Or.inl ⟨(q,b),⟨hq,hb⟩,hy.symm⟩)⟩⟩

/-- Interior seed points off the marked boundary on `jointLayoutR2`. -/
theorem slab_pocketOf {O : AnchoredOutput seed} (D : FitFamily O) (i : ℕ) (j : SlabRole) :
    ∃ x ∈ interior (slabTriadOf D i j).carrier,
      x ∉ (slabTriadOf D i j).boundary ∧ slabHeight O i j x = 1/2 := by
  let A := baseOf D i j
  let K := boundaryCollar U
  let d := shortDepth O i
  have hpos : 0 < (d:ℝ) := shortDepth_pos O i
  have hle : (d:ℝ) < 2 := mark_slab_depth_lt_two O i
  let a : WidthTwo := ⟨(d:ℝ)/2,⟨by linarith,by linarith⟩⟩
  let S := interior A ×ˢ Ioo collarZero d
  have hS : IsOpen (K.map '' S) :=
    collar_open_image_shallow (isOpen_interior.prod isOpen_Ioo)
      (fun z hz => lt_trans (show (z.2:ℝ) < (d:ℝ) from hz.2.2) hle)
  have hsub : K.map '' S ⊆ (slabTriadOf D i j).carrier :=
    image_mono (fun _ hx => ⟨interior_subset hx.1,Ioo_subset_Icc_self hx.2⟩)
  have hres : (interior A).Nonempty := by
    cases j
    · obtain ⟨p,hp,_⟩ := (D i).yAway_resident; exact ⟨p,hp⟩
    · exact (D i).yToward_interior
    · exact (D i).qAway_interior
    · exact (D i).qToward_interior
  obtain ⟨p,hp⟩ := hres
  have h₀ : collarZero < a := by change 0 < (d:ℝ)/2; positivity
  have h₁ : a < d := by change (d:ℝ)/2 < d; linarith
  refine ⟨K.map (p,a),(interior_maximal hsub hS) (mem_image_of_mem _ ⟨hp,h₀,h₁⟩),?_,?_⟩
  · intro hx
    rw [(slabTriadOf D i j).boundary_eq] at hx
    rcases hx with (⟨q,hq,he⟩ | ⟨q,hq,he⟩) | ⟨q,hq,he⟩
    · exact h₀.ne' ((congrArg Prod.snd (K.embedding.injective he)).symm.trans hq.2)
    · exact ((congrArg Prod.fst (K.embedding.injective he)) ▸ hq.1).2 hp
    · exact h₁.ne ((congrArg Prod.snd (K.embedding.injective he)).symm.trans hq.2)
  · rw [slabHeight_readOf D i j (interior_subset hp)]
    change ((d:ℝ)/2)/(d:ℝ) = 1/2; field_simp

end Poincare4D.H2N
