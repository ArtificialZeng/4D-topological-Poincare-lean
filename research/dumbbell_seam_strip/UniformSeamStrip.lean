import SeamAnnulusCoordinates

/-! A uniform actual closed strip across a whole original joining circle.
Compactness is used only after the one actual annular chart has been proved.
This is not a collar of the entire dumbbell boundary. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.DumbbellSeamStrip
open Set Metric Topology
open GlobalSelfPlumbing ActualParentKirbyBridge BoundaryPhaseCoordinates

abbrev ClosedStrip (a : ℝ) := (Icc (-a) a × Phase) × Icc (-a) a
abbrev OpenStrip (a : ℝ) := (Ioo (-a) a × Phase) × Ioo (-a) a

def stripShuffle : ((ℝ × Phase) × ℝ) ≃ₜ Flat :=
  (Homeomorph.prodAssoc ℝ Phase ℝ).trans
    (((Homeomorph.refl ℝ).prodCongr (Homeomorph.prodComm Phase ℝ)).trans
      (Homeomorph.prodAssoc ℝ ℝ Phase).symm)

def closedCoordinates (a : ℝ) (p : ClosedStrip a) : Flat :=
  (((p.1.1:ℝ),(p.2:ℝ)),p.1.2)

def openCoordinates (a : ℝ) (p : OpenStrip a) : Flat :=
  (((p.1.1:ℝ),(p.2:ℝ)),p.1.2)

theorem continuous_closedCoordinates (a : ℝ) : Continuous (closedCoordinates a) := by
  unfold closedCoordinates
  fun_prop

theorem injective_closedCoordinates (a : ℝ) : Function.Injective (closedCoordinates a) := by
  intro p q h
  apply Prod.ext
  · apply Prod.ext
    · exact Subtype.ext (congrArg (fun x : Flat => x.1.1) h)
    · exact congrArg (fun x : Flat => x.2) h
  · exact Subtype.ext (congrArg (fun x : Flat => x.1.2) h)

theorem isOpenEmbedding_openCoordinates (a : ℝ) : IsOpenEmbedding (openCoordinates a) :=
  stripShuffle.isOpenEmbedding.comp
    ((isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id).prodMap
      isOpen_Ioo.isOpenEmbedding_subtypeVal)

private theorem closedSquare_subset_of_open {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (h0 : (0,0) ∈ V) :
    ∃ a : ℝ, 0 < a ∧ ∀ (x y : Icc (-a) a), ((x:ℝ),(y:ℝ)) ∈ V := by
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp hV (0,0) h0
  refine ⟨r/2,half_pos hr,?_⟩
  intro x y
  apply hrV
  change ((x:ℝ),(y:ℝ)) ∈ ball (0:ℝ × ℝ) r
  rw [mem_ball_zero_iff]
  have hn : ‖((x:ℝ),(y:ℝ))‖ ≤ r/2 := by
    rw [Prod.norm_def]
    exact max_le (abs_le.mpr x.property) (abs_le.mpr y.property)
  exact hn.trans_lt (half_lt_self hr)

/-- Uniform width is derived for the entire phase circle. Both longitudinal
and transverse closed endpoints remain in the same actual ambient chart. -/
theorem exists_uniform_annular_chart (negative b : Bool) :
    ∃ (a : ℝ) (e : OpenPartialHomeomorph Flat S3), 0 < a ∧
      (∀ p : ClosedStrip a, closedCoordinates a p ∈ e.source) ∧
      (∀ ζ : Phase, e ((0,0),ζ) = CutParentCocore.sphereCocore negative b
        (tubeCutDisk negative ⟨ExplicitPeriodicTube.radius negative • (ζ:Plane),by
          rw [mem_closedBall_zero_iff,norm_smul,
            Real.norm_of_nonneg (ExplicitPeriodicTube.radius_pos negative).le,
            mem_sphere_zero_iff_norm.mp ζ.property,mul_one]⟩)) ∧
      (∀ p ∈ e.source, e p ∈ range (CutDumbbell.sphereBall negative) ↔ 0 ≤ p.1.2) ∧
      (∀ q : CornerSource (ExplicitPeriodicTube.radius negative), flatMap _ q ∈ e.source →
        ∃ hp : parameterMap _ q ∈ source,
          e (flatMap _ q) = map negative b ⟨parameterMap _ q,hp⟩) := by
  obtain ⟨e,hCenter,hUnion,hFormula⟩ := exists_annular_chart negative b
  have hc : ({(0,0)} : Set (ℝ × ℝ)) ×ˢ (univ : Set Phase) ⊆ e.source := by
    rintro ⟨x,ζ⟩ ⟨rfl,_⟩
    exact (hCenter ζ).1
  obtain ⟨V,W,hV,_,h0,hW,hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ e.open_source hc
  obtain ⟨a,ha,hbox⟩ := closedSquare_subset_of_open hV (h0 (mem_singleton (0,0)))
  refine ⟨a,e,ha,?_,fun ζ => (hCenter ζ).2,hUnion,hFormula⟩
  intro p
  exact hVW ⟨hbox p.1.1 p.2,hW (mem_univ p.1.2)⟩

private theorem annular_frontier_iff (e : OpenPartialHomeomorph Flat S3)
    (negative : Bool)
    (hA : ∀ p ∈ e.source, e p ∈ range (CutDumbbell.sphereBall negative) ↔ 0 ≤ p.1.2)
    (p : Flat) (hp : p ∈ e.source) :
    e p ∈ frontier (range (CutDumbbell.sphereBall negative)) ↔ p.1.2 = 0 := by
  let H : Set Flat := {p | 0 ≤ p.1.2}
  have hfront : frontier H = {p : Flat | p.1.2 = 0} := by
    have h := (isOpenMap_snd.comp isOpenMap_fst).preimage_frontier_eq_frontier_preimage
      (continuous_snd.comp continuous_fst : Continuous (fun p : Flat => p.1.2)) (Ici (0:ℝ))
    rw [frontier_Ici] at h
    exact h.symm
  have hi : e.IsImage H (range (CutDumbbell.sphereBall negative)) :=
    fun {p} hp => hA p hp
  have h := hi.frontier hp
  rw [hfront] at h
  exact h

/-- The actual entire joining circle has a genuine uniform two-sided strip
whose whole image reads the actual union by the sign of its time. -/
theorem exists_closed_seam_strip (negative b : Bool) :
    ∃ (a : ℝ) (e : OpenPartialHomeomorph Flat S3)
      (ρ : C(ClosedStrip a,S3)), 0 < a ∧
      IsClosedEmbedding ρ ∧
      (∀ p, ρ p = e (closedCoordinates a p)) ∧
      (∀ p, ρ p ∈ range (CutDumbbell.sphereBall negative) ↔ 0 ≤ (p.2:ℝ)) ∧
      (∀ p, ρ p ∈ frontier (range (CutDumbbell.sphereBall negative)) ↔ (p.2:ℝ) = 0) ∧
      (∀ ζ : Phase, e ((0,0),ζ) = CutParentCocore.sphereCocore negative b
        (tubeCutDisk negative ⟨ExplicitPeriodicTube.radius negative • (ζ:Plane),by
          rw [mem_closedBall_zero_iff,norm_smul,
            Real.norm_of_nonneg (ExplicitPeriodicTube.radius_pos negative).le,
            mem_sphere_zero_iff_norm.mp ζ.property,mul_one]⟩)) ∧
      (∀ q : CornerSource (ExplicitPeriodicTube.radius negative), flatMap _ q ∈ e.source →
        ∃ hp : parameterMap _ q ∈ source,
          e (flatMap _ q) = map negative b ⟨parameterMap _ q,hp⟩) ∧
      IsOpenEmbedding (fun p : OpenStrip a => e (openCoordinates a p)) := by
  obtain ⟨a,e,ha,hSource,hCenter,hUnion,hFormula⟩ := exists_uniform_annular_chart negative b
  let ρ : C(ClosedStrip a,S3) := ⟨fun p => e (closedCoordinates a p),
    e.continuousOn.comp_continuous (continuous_closedCoordinates a) hSource⟩
  have hinj : Function.Injective ρ := by
    intro p q h
    exact injective_closedCoordinates a (e.injOn (hSource p) (hSource q) h)
  refine ⟨a,e,ρ,ha,ρ.continuous.isClosedEmbedding hinj,fun _ => rfl,?_,?_,hCenter,hFormula,?_⟩
  · intro p
    exact hUnion _ (hSource p)
  · intro p
    exact annular_frontier_iff e negative hUnion _ (hSource p)
  · have hOpen : ∀ p : OpenStrip a, openCoordinates a p ∈ e.source := by
      intro p
      exact hSource ((⟨p.1.1.val,⟨p.1.1.property.1.le,p.1.1.property.2.le⟩⟩,p.1.2),
        ⟨p.2.val,⟨p.2.property.1.le,p.2.property.2.le⟩⟩)
    let i : OpenStrip a → e.source := fun p => ⟨openCoordinates a p,hOpen p⟩
    have hi : IsOpenEmbedding i := .of_comp _ e.open_source.isOpenEmbedding_subtypeVal
      (isOpenEmbedding_openCoordinates a)
    exact e.isOpenEmbedding_restrict.comp hi

end Poincare4D.DumbbellSeamStrip
