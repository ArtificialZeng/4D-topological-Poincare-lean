import DGPChartSmoothing
import DGPMotion

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Topology.Manifold
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

abbrev NativeChart (U : Opens P) :=
  PartialDiffeomorph nativeModel 𝓘(ℝ,nativeCoords) (W U) nativeCoords ∞

theorem finite_controlled_chart_balls {K O : Set ℂ} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) (f : ℂ → W U) (hf : ContinuousOn f O)
    (hNative : MapsTo f O (interiorStratum U)) :
    ∃ (n : ℕ) (a : Fin n → ℂ) (r : Fin n → ℝ) (d : Fin n → NativeChart U),
      (∀ i, 0 < r i) ∧
      (∀ i, closedBall (a i) (r i) ⊆ O ∩ f ⁻¹' (d i).source) ∧
      K ⊆ ⋃ i, ball (a i) (r i/2) := by
  classical
  have hLocal (x : K) : ∃ (d : NativeChart U) (r : ℝ), 0 < r ∧
      closedBall x.val r ⊆ O ∩ f ⁻¹' d.source := by
    have hx := hNative (hKO x.property)
    rw [I3Middle.physical_interior_native] at hx
    obtain ⟨d,hd,_,_,_⟩ := DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hx
    have hOpen := hf.isOpen_inter_preimage hO d.open_source
    obtain ⟨ε,hε,hεsub⟩ := Metric.isOpen_iff.mp hOpen x.val ⟨hKO x.property,hd⟩
    exact ⟨d,ε/2,half_pos hε,(closedBall_subset_ball (half_lt_self hε)).trans hεsub⟩
  choose d r hr hrsub using hLocal
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover (fun x : K => ball x.val (r x/2))
    (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos (hr ⟨x,hx⟩))⟩)
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,fun i => (e i).val.val,fun i => r (e i).val,fun i => d (e i).val,
    fun i => hr _,fun i => hrsub _,?_⟩
  intro z hz
  have h := hJ hz
  simp only [mem_iUnion] at h
  obtain ⟨i,hi,hzi⟩ := h
  exact mem_iUnion.mpr ⟨e.symm ⟨i,hi⟩,by simpa using hzi⟩

/-- Genuine finite-chart relative smoothing in the native carrier. The phase
retains the graph constraint and fixes the prescribed complement. -/
theorem smooth_disk_by_finite_charts (f : ℂ → W U)
    (hf : ContinuousOn f (closedBall 0 1)) {K O : Set ℂ}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hDisk : O ⊆ ball 0 1)
    (hNative : MapsTo f O (interiorStratum U))
    (hInit : ∀ z ∈ closedBall (0 : ℂ) 1, z ∉ K → SmoothAtDisk f z)
    (Q : Set (ℂ × W U)) (hQ : IsOpen Q) (hQf : ∀ z ∈ ball (0 : ℂ) 1, (z,f z) ∈ Q) :
    ∃ g : ℂ → W U, ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ g (closedBall 0 1) ∧
      Nonempty (DiskMotion Q Oᶜ f g) := by
  obtain ⟨n,a,r,d,hr,hsub,hCover⟩ := finite_controlled_chart_balls hK hO hKO f
    (hf.mono (hDisk.trans ball_subset_closedBall)) hNative
  let T (i : Fin n) := ((closedBall (a i) (r i))ᶜ ×ˢ (univ : Set (W U))) ∪
    ((univ : Set ℂ) ×ˢ (d i).source)
  let Q' := Q ∩ ⋂ i, T i
  have hQ' : IsOpen Q' := hQ.inter (isOpen_iInter_of_finite fun i =>
    (isClosed_closedBall.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod (d i).open_source))
  have hQ'f (z : ℂ) (hz : z ∈ ball 0 1) : (z,f z) ∈ Q' := by
    refine ⟨hQf z hz,mem_iInter.mpr (fun i => ?_)⟩
    by_cases h : z ∈ closedBall (a i) (r i)
    · exact Or.inr ⟨mem_univ _,(hsub i h).2⟩
    · exact Or.inl ⟨h,mem_univ _⟩
  have hSub (j : Fin n) : ball (a j) (r j) ⊆ O :=
    ball_subset_closedBall.trans (fun _ hz => (hsub j hz).1)
  have hStep (k : ℕ) : k ≤ n → ∃ g : ℂ → W U,
      ContinuousOn g (closedBall 0 1) ∧ Nonempty (DiskMotion Q' Oᶜ f g) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, SmoothAtDisk f z → SmoothAtDisk g z) ∧
      (∀ i : Fin n, i.val < k → ∀ z ∈ closedBall (a i) (r i/2), SmoothAtDisk g z) := by
    induction k with
    | zero =>
      intro _
      exact ⟨f,hf,⟨DiskMotion.refl hf hQ'f⟩,fun _ _ h => h,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      intro hk
      obtain ⟨g,hg,⟨H⟩,hOld,hDone⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin n := ⟨k,by omega⟩
      have hQ'g (z : ℂ) (hz : z ∈ ball 0 1) : (z,g z) ∈ Q' := by
        have he := H.finish ⟨z,ball_subset_closedBall hz⟩
        have h := H.graph 1 ⟨z,ball_subset_closedBall hz⟩ hz
        change (z,H.move (1,⟨z,ball_subset_closedBall hz⟩)) ∈ Q' at h
        rwa [he] at h
      have hChart : MapsTo g (ball (a i) (r i)) (d i).source := by
        intro z hz
        have h := mem_iInter.mp (hQ'g z (hDisk (hSub i hz))).2 i
        rcases h with ha | hb
        · exact (ha.1 (ball_subset_closedBall hz)).elim
        · exact hb.2
      obtain ⟨g',F,hg',hNow,hPrev,hFix,h0,h1,hG⟩ :=
        smooth_disk_in_chart (d i) g hg (isCompact_closedBall _ _) isOpen_ball
          (closedBall_subset_ball (half_lt_self (hr i))) ((hSub i).trans hDisk) hChart Q' hQ' hQ'g
      let G : DiskMotion Q' Oᶜ g g' :=
        ⟨F,h0,h1,fun t z hz => hFix t z (fun h => hz (hSub i h)),hG⟩
      refine ⟨g',hg',⟨H.trans G hf hg hg'⟩,fun z hz hs => hPrev z hz (hOld z hz hs),?_⟩
      intro j hj z hz
      by_cases he : j = i
      · subst j
        exact hNow z hz
      · have hlt : j.val < k := by
          have hne : j.val ≠ k := fun h => he (Fin.ext h)
          omega
        exact hPrev z (hDisk (hSub j (closedBall_subset_ball (half_lt_self (hr j)) hz))
          |> ball_subset_closedBall) (hDone j hlt z hz)
  obtain ⟨g,hg,⟨H⟩,hOld,hAll⟩ := hStep n le_rfl
  refine ⟨g,?_,⟨⟨H.move,H.start,H.finish,H.fixed,fun t z hz => (H.graph t z hz).1⟩⟩⟩
  intro z hz
  by_cases h : z ∈ K
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover h)
    exact hAll i i.isLt z (ball_subset_closedBall hi)
  · exact hOld z hz (hInit z hz h)

theorem smooth_admitted_complex_disk {X : Set (W U)} {N : NeatFrontier U X} {B V : Set (W U)}
    (Q : AdmittedDisk N B V ℂ) (hV : IsOpen V) (hNative : V ⊆ interiorStratum U) :
    ∃ (r' : ℝ) (g : ℂ → W U), Q.r < r' ∧ r' < 1 ∧
      ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ g (closedBall 0 1) ∧
      Nonempty (DiskMotion (univ ×ˢ V) (ball 0 r')ᶜ Q.seed g) := by
  let r' := (Q.r+1)/2
  have hrr : Q.r < r' := by dsimp [r']; linarith [Q.r_lt_one]
  have hr' : r' < 1 := by dsimp [r']; linarith [Q.r_lt_one]
  have hInit (z : ℂ) (hz : z ∈ closedBall 0 1) (hzr : z ∉ closedBall 0 Q.r) :
      SmoothAtDisk Q.seed z := by
    have h : Q.r < ‖z‖ := lt_of_not_ge fun hh => hzr (mem_closedBall_zero_iff.mpr hh)
    have hO : IsOpen {z : ℂ | Q.r < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hN := (hO.mem_nhds h : _ ∈ 𝓝 z)
    have hM : shell ℂ Q.r ∈ 𝓝[closedBall (0 : ℂ) 1] z := by
      exact mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hN))
        (fun x hx => ⟨hx.1,(show Q.r < ‖x‖ from hx.2).le⟩)
    exact (Q.collar_smooth z ⟨hz,h.le⟩).mono_of_mem_nhdsWithin hM
  obtain ⟨g,hg,H⟩ := smooth_disk_by_finite_charts Q.seed Q.continuous
    (isCompact_closedBall 0 Q.r) isOpen_ball (closedBall_subset_ball hrr)
    (ball_subset_ball hr'.le) (fun z hz => hNative (Q.moving (ball_subset_ball hr'.le hz)))
    hInit (univ ×ˢ V) (isOpen_univ.prod hV) (fun z hz => ⟨mem_univ _,Q.moving hz⟩)
  exact ⟨r',g,hrr,hr',hg,H⟩

end Poincare4D.H1.Handle.DGP
