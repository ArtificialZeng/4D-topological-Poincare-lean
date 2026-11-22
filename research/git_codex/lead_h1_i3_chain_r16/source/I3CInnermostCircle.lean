import I3CContourCompact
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
    (hIn : diskFrontierPreimage N G.read ⊆ cutBall) (C : contourComponents N G.read) :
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
      refine ⟨⟨hIn hL,?_⟩,hL.2⟩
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

/-- With no boundary crossings, the actual finite regular frontier has an
innermost cut in the open disk. All circle and support data are selected. -/
theorem innermost_circle_of_finite_interior_contours {X : Set (W U)} {N : NeatFrontier U X}
    {B V : Set (W U)} {Q : DGP.AdmittedDisk N B V (Disk 2)} (G : DGP.RelativeDiskResult Q)
    [Finite (contourComponents N G.read)]
    (hIn : diskFrontierPreimage N G.read ⊆ cutBall)
    (hL : (diskFrontierPreimage N G.read).Nonempty) : Nonempty (InteriorCutCircle N G.read) := by
  classical
  let L := diskFrontierPreimage N G.read
  let J := contourComponents N G.read
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨z,hz⟩ := hL
  let j₀ : J := ⟨_,z,hz,rfl⟩
  have hFin : (Finset.univ : Finset J).Nonempty := ⟨j₀,Finset.mem_univ _⟩
  choose g hg hr using interior_contour_has_circle_read G hIn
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
  have hRange (i : J) : range (f i) = i.val := by
    dsimp only [f]
    rw [range_comp,q.surjective.range_eq,image_univ,hr]
  have hd : ((Finset.univ : Finset J) : Set J).Pairwise
      (fun i j => Disjoint (range (f i)) (range (f j))) := by
    intro i _ j _ hij
    rw [hRange,hRange]
    exact contours_disjoint N G.read hij
  obtain ⟨i,-,F,hF,hball,hclosed,δ,hδ,hclear⟩ :=
    exists_innermost_circle_disk (Finset.univ : Finset J) hFin f hf hd
  have hbdry : F '' cutCircle = i.val := by
    rw [← hRange i]
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv⟩,(hF ⟨v,hv⟩).symm⟩
    · rintro ⟨v,rfl⟩
      exact ⟨v.val,v.property,hF v⟩
  have hiL : i.val ⊆ L := contour_subset i
  have hCtop : Schoenflies.IsJordanCurve i.val := by
    rw [← hbdry]
    exact isJordanCurve_image_sphere F 0 zero_lt_one
  let id := Homeomorph.refl (Disk 2)
  have hSphere : Schoenflies.IsJordanCurve cutCircle := by
    simpa [id] using isJordanCurve_image_sphere id 0 zero_lt_one
  have hInsideSphere : Schoenflies.inside cutCircle = cutBall := by
    simpa [id] using (image_ball_eq_inside_image_sphere id 0 zero_lt_one).symm
  have hInside : Schoenflies.inside i.val ⊆ cutBall := by
    rw [← hInsideSphere]
    apply inside_subset_of_subset_closure_inside (Schoenflies.jordan_curve_theorem hSphere)
      (Schoenflies.jordan_curve_theorem hCtop)
    rw [hInsideSphere]
    exact hiL.trans (hIn.trans subset_closure)
  have hbox : F '' cutDisk ⊆ cutBall := by
    have hsplit : cutDisk = cutBall ∪ cutCircle := by
      ext w
      simp [cutDisk,cutBall,cutCircle,le_iff_lt_or_eq]
    rw [hsplit,image_union,hbdry,hball,hRange]
    exact union_subset hInside (hiL.trans hIn)
  let K := F '' cutDisk
  let O := cutBall ∩ thickening δ K
  have hLevel : {w | w ∈ O ∧ N.ρ (G.read w) = N.c} = i.val := by
    ext w
    constructor
    · rintro ⟨hwO,hw⟩
      have hwL : w ∈ L := ⟨ball_subset_closedBall hwO.1,hw⟩
      let j : J := ⟨_,w,hwL,rfl⟩
      have hwj : w ∈ j.val := mem_connectedComponentIn hwL
      by_cases hj : j = i
      · exact hj ▸ hwj
      · have hn := hclear j (Finset.mem_univ _) hj
        exact (disjoint_left.mp hn (thickening_subset_cthickening _ _ hwO.2)
          ((hRange j).symm ▸ hwj)).elim
    · intro hw
      have hwK : w ∈ K := image_mono sphere_subset_closedBall (hbdry.symm ▸ hw)
      exact ⟨⟨hbox hwK,self_subset_thickening hδ _ hwK⟩,(hiL hw).2⟩
  have hKE : K = closure (Schoenflies.inside i.val) := hclosed.trans (congrArg (fun t => closure (Schoenflies.inside t)) (hRange i))
  refine ⟨⟨O,isOpen_ball.inter isOpen_thickening,inter_subset_left,?_,?_,?_,?_⟩⟩
  · rw [hLevel,← hRange i]
    exact isCompact_range (hf i (Finset.mem_univ _)).continuous
  · rw [hLevel,← hRange i]
    exact isConnected_range (hf i (Finset.mem_univ _)).continuous
  · rw [hLevel,← hKE]
    exact hbox
  · rw [hLevel]
    intro w hw h
    have hwK : w ∈ K := hKE.symm ▸ subset_closure hw
    have hm : w ∈ i.val := hLevel ▸ (show w ∈ {w | w ∈ O ∧ N.ρ (G.read w) = N.c} from
      ⟨⟨hbox hwK,self_subset_thickening hδ _ hwK⟩,h⟩)
    have hIw : w ∈ F '' cutBall := by rw [hball,hRange]; exact hw
    have hCw : w ∈ F '' cutCircle := hbdry.symm ▸ hm
    obtain ⟨v,hv,hev⟩ := hIw
    obtain ⟨v',hv',hev'⟩ := hCw
    have he := F.injective (hev.trans hev'.symm)
    exact (mem_ball_zero_iff.mp hv).ne (he.symm ▸ mem_sphere_zero_iff_norm.mp hv')

/-- Residual selection when every disk with an intersection has a crossing
on its own boundary. The conclusion can still select a separate circle. -/
def BoundaryEncounterSelectionLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), 0 < S.complexity →
    (∀ i : Fin S.geometry.presentation.count,
      (diskFrontierPreimage N (S.geometry.disk i).read).Nonempty →
        ¬ diskFrontierPreimage N (S.geometry.disk i).read ⊆ cutBall) →
    SettledExchange n X ∨
      (∃ i : Fin S.geometry.presentation.count,
        Nonempty (InteriorCutCircle N (S.geometry.disk i).read)) ∨
      Nonempty (BoundaryCut S.geometry)

theorem innermost_exchange_selection_of_boundary_encounters (R : OriginalRealization U)
    (h : BoundaryEncounterSelectionLeaf R) : InnermostExchangeSelectionLeaf R := by
  classical
  intro m b n X N S hCount
  by_cases hInt : ∃ i : Fin S.geometry.presentation.count,
    (diskFrontierPreimage N (S.geometry.disk i).read).Nonempty ∧
      diskFrontierPreimage N (S.geometry.disk i).read ⊆ cutBall
  · obtain ⟨i,hi,hIn⟩ := hInt
    let _ : Finite S.geometry.Components := S.finite_contours
    let _ : Finite (contourComponents N (S.geometry.disk i).read) :=
      Finite.of_injective (fun c => (⟨i,c⟩ : S.geometry.Components)) (by
        intro a b he
        simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using he)
    exact Or.inr (Or.inl ⟨i,innermost_circle_of_finite_interior_contours (S.geometry.disk i) hIn hi⟩)
  · exact h m b n X N S hCount (fun i hi hIn => hInt ⟨i,hi,hIn⟩)

end Poincare4D.H1.Handle.I3C
