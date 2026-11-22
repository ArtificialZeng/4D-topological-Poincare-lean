import DGPFamilyEmbedding
import DGPFamilyRegular
import DGPShellJets

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

private abbrev D := closedBall (0 : ℂ) 1

namespace DiskMotion

private theorem shell_eq {Q : Set (ℂ × W U)} {r : ℝ} {f g : ℂ → W U}
    (H : DiskMotion Q (ball 0 r)ᶜ f g) : EqOn g f (shell ℂ r) :=
  fun _ hx => H.fixed_end ⟨hx.1,fun h => (not_lt_of_ge hx.2) (mem_ball_zero_iff.mp h)⟩

private def laterShell {Q : Set (ℂ × W U)} {s r : ℝ} {f g : ℂ → W U}
    (H : DiskMotion Q (ball 0 s)ᶜ f g) (h : s ≤ r) : DiskMotion Q (ball 0 r)ᶜ f g where
  move := H.move
  start := H.start
  finish := H.finish
  fixed := fun t z hz => H.fixed t z (fun h' => hz (ball_subset_ball h h'))
  graph := H.graph

private theorem moving {V : Set (W U)} {S : Set ℂ} {f g : ℂ → W U}
    (H : DiskMotion (univ ×ˢ V) S f g) : MapsTo g (ball 0 1) V := by
  intro z hz
  have h := (H.graph 1 ⟨z,ball_subset_closedBall hz⟩ hz).2
  exact H.finish ⟨z,ball_subset_closedBall hz⟩ ▸ h

end DiskMotion

/-- The full shared relative general-position conclusion on the unit complex
disk. All three phases of the homotopy keep its outer shell literally fixed. -/
theorem relative_disk_general_position_complex {X : Set (W U)} (N : NeatFrontier U X)
    (B : Set (W U)) {k : ℕ} (V : Fin k → Set (W U)) (hV : ∀ i, IsOpen (V i))
    (hVi : ∀ i, V i ⊆ B ∩ interiorStratum U)
    (Q : ∀ i, AdmittedDisk N B (V i) ℂ)
    (hQ : Pairwise (fun i j => Disjoint ((Q i).seed '' shell ℂ (Q i).r)
      ((Q j).seed '' shell ℂ (Q j).r))) :
    ∃ G : ∀ i, RelativeDiskResult (Q i),
      Pairwise (fun i j => Disjoint ((G i).read '' D) ((G j).read '' D)) := by
  classical
  have hNat (i : Fin k) : V i ⊆ interiorStratum U := fun _ hz => (hVi i hz).2
  choose s f hrS hs hf Hf using fun i => smooth_admitted_complex_disk (Q i) (hV i) (hNat i)
  let t (i : Fin k) := (s i+1)/2
  have hst (i : Fin k) : s i < t i := by dsimp [t]; linarith [hs i]
  have ht (i : Fin k) : t i < 1 := by dsimp [t]; linarith [hs i]
  let K (i : Fin k) := closedBall (0 : ℂ) (s i)
  let O (i : Fin k) := ball (0 : ℂ) (t i)
  let A (i : Fin k) := (Hf i).some
  have hOutside (i : Fin k) {z : ℂ} (hz : z ∈ D) (hK : z ∉ K i) : z ∈ shell ℂ (s i) :=
    ⟨hz,le_of_lt (lt_of_not_ge fun h => hK (mem_closedBall_zero_iff.mpr h))⟩
  have hShell (i : Fin k) : shell ℂ (s i) ⊆ shell ℂ (Q i).r :=
    fun _ hz => ⟨hz.1,(hrS i).le.trans hz.2⟩
  obtain ⟨g,hg,Hg,hgr,hgi,hgs⟩ := embed_smooth_complex_disk_family f hf K O
    (fun _ => isCompact_closedBall _ _) (fun _ => isOpen_ball)
    (fun i => closedBall_subset_ball (hst i)) (fun i => ball_subset_ball (ht i).le)
    V hV hNat (fun i => (A i).moving)
    (fun i z hz hK => (shell_jets_from_admission (Q i) (hrS i).le (hs i) (hf i)
      (A i).shell_eq (hOutside i hz hK)).1) (by
    intro i j x hx y hy hxy hKx hKy
    have hX := hOutside i hx hKx
    have hY := hOutside j hy hKy
    rw [(A i).shell_eq hX,(A j).shell_eq hY]
    by_cases hij : i = j
    · subst j
      exact fun he => hxy (Prod.ext rfl ((Q i).collar_inj (hShell i hX) (hShell i hY) he))
    · intro he
      exact Set.disjoint_left.mp (hQ hij) (mem_image_of_mem _ (hShell i hX))
        ⟨y,hShell j hY,he.symm⟩)
  let C (i : Fin k) := ((A i).laterShell (hst i).le).trans (Hg i).some
    (Q i).continuous (hf i).continuousOn (hg i).continuousOn
  let r (i : Fin k) := (t i+1)/2
  have htr (i : Fin k) : t i < r i := by dsimp [r]; linarith [ht i]
  have hr (i : Fin k) : r i < 1 := by dsimp [r]; linarith [ht i]
  obtain ⟨b,hb,hbi,hbr,hbreg,Hb,hbs⟩ := regularize_embedded_complex_family N g hg hgi hgr hgs
    V hV hNat (fun i => (C i).moving) t r htr hr (by
      intro i z hz htz hLevel
      exact (shell_jets_from_admission (Q i) ((hrS i).trans (hst i)).le (ht i)
        (hg i) (C i).shell_eq ⟨hz,htz⟩).2 hLevel)
  let H (i : Fin k) := ((C i).laterShell (htr i).le).trans (Hb i).some
    (Q i).continuous (hg i).continuousOn (hb i).continuousOn
  refine ⟨fun i => ⟨b i,hb i,hbi i,hbr i,hbreg i,r i,
    (hrS i).trans ((hst i).trans (htr i)),hr i,(H i).shell_eq,(H i).move,(H i).start,(H i).finish,
    fun time z hz => (H i).fixed time z (fun hz' => not_lt_of_ge hz (mem_ball_zero_iff.mp hz')),
    ?_,fun time z hz => ((H i).graph time z hz).2⟩,hbs⟩
  rintro ⟨time,z⟩
  by_cases h : z.val ∈ ball 0 1
  · exact (hVi i ((H i).graph time z h).2).1
  · have hf : z.val ∈ (ball 0 (r i))ᶜ := fun hz => h (ball_subset_ball (hr i).le hz)
    change (H i).move (time,z) ∈ B
    rw [(H i).fixed time z hf]
    exact (Q i).band z.property

end Poincare4D.H1.Handle.DGP
