import I3CInnermostCircle
import DifferentialGeometry.Topology.PlanarJordan.RegularCurve

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport PlanarJordan
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

private theorem contour_subset {X : Set (W U)} {N : NeatFrontier U X} {f : Disk 2 → W U}
    (C : contourComponents N f) : C.val ⊆ diskFrontierPreimage N f := by
  obtain ⟨z,_,h⟩ := C.property
  exact h.symm ▸ connectedComponentIn_subset _ _

private theorem contours_disjoint {X : Set (W U)} (N : NeatFrontier U X) (f : Disk 2 → W U) :
    Pairwise (fun C C' : contourComponents N f => Disjoint C.val C'.val) := by
  intro C C' hne
  obtain ⟨x,hx,hc⟩ := C.property
  obtain ⟨y,hy,hc'⟩ := C'.property
  apply disjoint_left.mpr
  intro z hz hz'
  rw [hc,connectedComponentIn_eq_image hx] at hz
  rw [hc',connectedComponentIn_eq_image hy] at hz'
  obtain ⟨z₁,hz₁,he₁⟩ := hz
  obtain ⟨z₂,hz₂,he₂⟩ := hz'
  have hzz : z₁ = z₂ := Subtype.ext (he₁.trans he₂.symm)
  subst z₂
  apply hne
  apply Subtype.ext
  rw [hc,connectedComponentIn_eq_image hx,hc',connectedComponentIn_eq_image hy]
  exact congrArg (Set.image Subtype.val) ((connectedComponent_eq hz₁).trans (connectedComponent_eq hz₂).symm)

private theorem interior_contour_has_circle_read {X : Set (W U)} {N : NeatFrontier U X}
    {B V : Set (W U)} {Q : DGP.AdmittedDisk N B V (Disk 2)} (G : DGP.RelativeDiskResult Q)
    [Finite (contourComponents N G.read)]
    (C : contourComponents N G.read) (hIn : C.val ⊆ cutBall) :
    ∃ γ : AddCircle (1 : ℝ) → Disk 2,
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Disk 2) ∞ γ ∧ range γ = C.val := by
  classical
  let L := diskFrontierPreimage N G.read
  let J := contourComponents N G.read
  let : CompactSpace L := isCompact_iff_compactSpace.mp (disk_frontier_preimage_compact G.smooth.continuousOn)
  have hCompact (j : J) : IsCompact j.val := by
    obtain ⟨z,hz,h⟩ := j.property
    rw [h,connectedComponentIn_eq_image hz]
    exact (isClosed_connectedComponent (x := (⟨z,hz⟩ : L))).isCompact.image continuous_subtype_val
  obtain ⟨z,hz,hC⟩ := C.property
  have hConn : IsConnected C.val := by
    rw [hC,connectedComponentIn_eq_image hz]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  let S := ⋃ j : {j : J // j ≠ C}, j.val.val
  have hS : IsClosed S := isClosed_iUnion_of_finite (fun j => (hCompact j.val).isClosed)
  let O := cutBall \ S
  have hO : IsOpen O := isOpen_ball.sdiff hS
  have heq : {w | w ∈ O ∧ N.ρ (G.read w) = N.c} = C.val := by
    ext w
    constructor
    · rintro ⟨⟨hwB,hwS⟩,hw⟩
      have hwL : w ∈ L := ⟨ball_subset_closedBall hwB,hw⟩
      let j : J := ⟨_,w,hwL,rfl⟩
      have hmem : w ∈ j.val := mem_connectedComponentIn hwL
      by_cases h : j = C
      · exact h ▸ hmem
      · exact (hwS (mem_iUnion.mpr ⟨⟨j,h⟩,hmem⟩)).elim
    · intro hw
      have hL := contour_subset C hw
      refine ⟨⟨hIn hw,?_⟩,hL.2⟩
      intro hs
      obtain ⟨j,hj⟩ := mem_iUnion.mp hs
      exact disjoint_left.mp (contours_disjoint N G.read j.property) hj hw
  have hg : ContDiffOn ℝ ∞ (N.ρ ∘ G.read) O :=
    contMDiffOn_iff_contDiffOn.mp (N.smooth.comp_contMDiffOn
      (G.smooth.mono (fun _ h => ball_subset_closedBall h.1)))
  have hReg (w : Disk 2) (hw : w ∈ O) (he : (N.ρ ∘ G.read) w = N.c) :
      fderiv ℝ (N.ρ ∘ G.read) w ≠ 0 := by
    have h := G.regular w (ball_subset_closedBall hw.1) he
    rwa [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hw.1) ball_subset_closedBall)] at h
  obtain ⟨γ,hγ,hRange⟩ := exists_circle_embedding_of_isCompact_isConnected_regular_level
    (by simp [Disk]) hO hg (heq.symm ▸ hCompact C) (heq.symm ▸ hConn) hReg
  exact ⟨γ,hγ,hRange.trans heq⟩

/-- A disk can have an innermost internal circle even when other components
reach its boundary. Once one internal component exists the boundary-crossing
components stay outside the selected closed Jordan cut. -/
theorem innermost_circle_when_some_component_is_interior {X : Set (W U)} {N : NeatFrontier U X}
    {B V : Set (W U)} {Q : DGP.AdmittedDisk N B V (Disk 2)} (G : DGP.RelativeDiskResult Q)
    [Finite (contourComponents N G.read)]
    (hSome : ∃ C : contourComponents N G.read, C.val ⊆ cutBall) :
    Nonempty (InteriorCutCircle N G.read) := by
  classical
  let L := diskFrontierPreimage N G.read
  let J₀ := contourComponents N G.read
  let J := {C : J₀ // C.val ⊆ cutBall}
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨j₀,hj₀⟩ := hSome
  have hFin : (Finset.univ : Finset J).Nonempty := ⟨⟨j₀,hj₀⟩,Finset.mem_univ _⟩
  have hCircle (j : J) := interior_contour_has_circle_read G j.val j.property
  choose g hg hr using hCircle
  let r := Complex.orthonormalBasisOneI.repr
  let a : Circle ≃ₜ sphere (0 : Disk 2) 1 :=
    r.toHomeomorph.subtype (fun z => by
      change z ∈ sphere (0 : ℂ) 1 ↔ r z ∈ sphere 0 1
      rw [mem_sphere_zero_iff_norm,mem_sphere_zero_iff_norm,r.norm_map])
  let q : sphere (0 : Disk 2) 1 ≃ₜ AddCircle (1 : ℝ) :=
    a.symm.trans (AddCircle.homeomorphCircle one_ne_zero).symm
  let f : J → ↥cutCircle → Disk 2 := fun i => g i ∘ q
  have hf (i : J) (_ : i ∈ (Finset.univ : Finset J)) : IsEmbedding (f i) :=
    (hg i).isEmbedding.comp q.isEmbedding
  have hRange (i : J) : range (f i) = i.val.val := by
    dsimp only [f]
    rw [range_comp,q.surjective.range_eq,image_univ,hr]
  have hd : ((Finset.univ : Finset J) : Set J).Pairwise
      (fun i j => Disjoint (range (f i)) (range (f j))) := by
    intro i _ j _ hij
    rw [hRange,hRange]
    exact contours_disjoint N G.read (fun e => hij (Subtype.ext e))
  obtain ⟨i,-,F,hF,hball,hclosed,δ,hδ,hclear⟩ :=
    exists_innermost_circle_disk (Finset.univ : Finset J) hFin f hf hd
  have hbdry : F '' cutCircle = i.val.val := by
    rw [← hRange i]
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv⟩,(hF ⟨v,hv⟩).symm⟩
    · rintro ⟨v,rfl⟩
      exact ⟨v.val,v.property,hF v⟩
  have hiL : i.val.val ⊆ L := contour_subset i.val
  have hCtop : Schoenflies.IsJordanCurve i.val.val := by
    rw [← hbdry]
    exact isJordanCurve_image_sphere F 0 zero_lt_one
  let id := Homeomorph.refl (Disk 2)
  have hSphere : Schoenflies.IsJordanCurve cutCircle := by
    simpa [id] using isJordanCurve_image_sphere id 0 zero_lt_one
  have hInsideSphere : Schoenflies.inside cutCircle = cutBall := by
    simpa [id] using (image_ball_eq_inside_image_sphere id 0 zero_lt_one).symm
  have hInside : Schoenflies.inside i.val.val ⊆ cutBall := by
    have hs : i.val.val ⊆ closure (Schoenflies.inside cutCircle) :=
      i.property.trans (subset_closure.trans (congrArg closure hInsideSphere).symm.subset)
    exact (inside_subset_of_subset_closure_inside (Schoenflies.jordan_curve_theorem hSphere)
      (Schoenflies.jordan_curve_theorem hCtop) hs).trans hInsideSphere.subset
  have hbox : F '' cutDisk ⊆ cutBall := by
    have hsplit : cutDisk = cutBall ∪ cutCircle := by
      ext w
      simp [cutDisk,cutBall,cutCircle,le_iff_lt_or_eq]
    rw [hsplit,image_union,hbdry,hball,hRange]
    exact union_subset hInside (i.property)
  let K := F '' cutDisk
  let Z := i.val.val
  have hK : K = closure (Schoenflies.inside Z) :=
    hclosed.trans (congrArg (fun t => closure (Schoenflies.inside t)) (hRange i))
  have hSep := Schoenflies.jordan_curve_theorem hCtop
  let : CompactSpace L := isCompact_iff_compactSpace.mp (disk_frontier_preimage_compact G.smooth.continuousOn)
  have hComps (j : J₀) : IsCompact j.val ∧ IsConnected j.val := by
    obtain ⟨x,hx,h⟩ := j.property
    rw [h,connectedComponentIn_eq_image hx]
    exact ⟨(isClosed_connectedComponent (x := (⟨x,hx⟩ : L))).isCompact.image continuous_subtype_val,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn⟩
  have hKj (j : J₀) (hj : j ≠ i.val) : Disjoint K j.val := by
    by_cases hInsideJ : j.val ⊆ cutBall
    · let j' : J := ⟨j,hInsideJ⟩
      have hj' : j' ≠ i := fun h => hj (congrArg Subtype.val h)
      have hC := hclear j' (Finset.mem_univ _) hj'
      rw [hRange j'] at hC
      refine hC.mono_left ?_
      exact (self_subset_thickening hδ _).trans (thickening_subset_cthickening _ _)
    · obtain ⟨w,hw,hwOut⟩ := not_subset.mp hInsideJ
      have hdJ : Disjoint j.val Z := contours_disjoint N G.read hj
      have hCov : j.val ⊆ Schoenflies.inside Z ∪ Schoenflies.outside Z := by
        rw [Schoenflies.inside_union_outside]
        exact fun _ hjx hx => disjoint_left.mp hdJ hjx hx
      have hOut := ((hComps j).2.isPreconnected.subset_or_subset
        hSep.isOpen_inside hSep.isOpen_outside Schoenflies.disjoint_inside_outside hCov).resolve_left
        (fun h => hwOut (hInside (h hw)))
      rw [hK]
      exact (Schoenflies.disjoint_inside_outside.closure_left hSep.isOpen_outside).mono_right hOut
  let other := ⋃ j : {j : J₀ // j ≠ i.val}, j.val.val
  have hoClosed : IsClosed other := isClosed_iUnion_of_finite (fun j => (hComps j.val).1.isClosed)
  let O := cutBall \ other
  have hOpen : IsOpen O := isOpen_ball.sdiff hoClosed
  have hKO : K ⊆ O := by
    intro w hw
    refine ⟨hbox hw,?_⟩
    intro ho
    obtain ⟨j,hj⟩ := mem_iUnion.mp ho
    exact disjoint_left.mp (hKj j.val j.property) hw hj
  have hZero : {w | w ∈ O ∧ N.ρ (G.read w) = N.c} = Z := by
    ext w
    constructor
    · rintro ⟨hw,he⟩
      have hwL : w ∈ L := ⟨ball_subset_closedBall hw.1,he⟩
      let j : J₀ := ⟨_,w,hwL,rfl⟩
      have hwj : w ∈ j.val := mem_connectedComponentIn hwL
      by_cases hj : j = i.val
      · exact Eq.mp (congrArg (fun C : J₀ => w ∈ C.val) hj) hwj
      · exact (hw.2 (mem_iUnion.mpr ⟨⟨j,hj⟩,hwj⟩)).elim
    · intro hw
      have hwK : w ∈ K := image_mono sphere_subset_closedBall (hbdry.symm ▸ hw)
      exact ⟨hKO hwK,(hiL hw).2⟩
  refine ⟨⟨O,hOpen,Set.sdiff_subset,?_,?_,?_,?_⟩⟩
  · rw [hZero]
    exact (hComps i.val).1
  · rw [hZero]
    exact (hComps i.val).2
  · rw [hZero,← hK]
    exact hbox
  · rw [hZero]
    intro w hw he
    have hwO := hKO (hK.symm ▸ subset_closure hw)
    exact hw.1 (hZero ▸ (show w ∈ {z | z ∈ O ∧ N.ρ (G.read z) = N.c} from ⟨hwO,he⟩))

end Poincare4D.H1.Handle.I3C
