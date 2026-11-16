import PCA2MainS4
import PCA2EmbWindow

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.ParentCollarLead.PCE
open PCA2
open GlobalSelfPlumbing (normalRadius)
open DifferentialGeometry.Topology (loopCircle)

/-- Continuity of the depth parameter also holds at its zero set. -/
theorem continuous_regDepth (lam : ℝ → ℝ) (hlam : Continuous lam) :
    Continuous (fun q : ℂ × ℂ => regDepth lam (-q.1.im) q.2) :=
  Real.continuous_sqrt.comp
    ((((Complex.continuous_im.comp continuous_fst).neg).pow 2).add
      ((hlam.comp (continuous_norm.comp continuous_snd)).pow 2))

/-- The closed core is retained as a domain, including its disk rim. -/
theorem core_subset_parent {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) :
    SmoothStageLead.seamModelCore (ExplicitFiniteGeneratorTubes.radius sign k) ⊆
      parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε := by
  intro q hq
  rcases hq with ⟨hzero, hnorm⟩
  refine ⟨⟨?_, ?_, Or.inl hzero.le⟩, hzero.le⟩
  · simpa only [hzero, abs_zero] using C.ε_pos
  · linarith [C.ε_pos]

/-- The attaching-map branch is continuous on the entire closed core. -/
theorem continuousOn_pieceMap_core {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) :
    ContinuousOn (pieceMap C N)
      (SmoothStageLead.seamModelCore (ExplicitFiniteGeneratorTubes.radius sign k)) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let D := SmoothStageLead.seamModelCore (ExplicitFiniteGeneratorTubes.radius sign k)
  let a : D → FiniteKinkPorts.OuterTorus N := fun q => coreTorus sign k N q q.2.2
  have ha : Continuous a := by
    apply Continuous.prodMk
    · exact (FiniteOuterCoordinates.circleCoordinate N).symm.continuous.comp
        ((AddCircle.continuous_mk' (1 : ℝ)).comp
          (Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)))
    · have hw : Continuous (fun q : D => (q : ℂ × ℂ).2) :=
        continuous_snd.comp continuous_subtype_val
      exact ((continuous_const (y := (normalRadius / ExplicitFiniteGeneratorTubes.radius sign k : ℝ))).smul hw).subtype_mk _
  have he : (fun q : D => pieceMap C N q) =
      (fun q : D => CoreFramedTubeBridge.explicitAttachMap sign (fun _ => N) k (a q)) := by
    funext q
    obtain ⟨b, hb, hb', hmap⟩ := pieceMap_trace C N q (core_subset_parent C q.2) q.2.1 q.2.2
    rw [hmap]
    congr 1
    apply Prod.ext
    · exact hb
    · exact Subtype.ext hb'
  change Continuous (fun q : D => pieceMap C N q)
  rw [he]
  exact (CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap sign (fun _ => N) k).continuous.comp ha

/-- Each prepared negative cone is continuous on its actual polar domain. -/
theorem continuous_prepared_negative_cone {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) :
    Continuous (fun q : junctionNeg j (ExplicitFiniteGeneratorTubes.radius sign k) T.ρ T.coordinates.η =>
      jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q) :=
  (prepared_polar_embedding T j).continuous

end Poincare4D.ParentCollarLead.PCE
