import PCA2ReadoutPieces

/-! Closed-core inverse and the actual within-piece injection suppliers. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ParentCollarLead.PCA2
open GlobalSelfPlumbing (normalRadius)
open DifferentialGeometry.Topology (loopCircle)

def coreAttachInverse {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
    (p : FiniteKinkPlumbing.Space sign) : FiniteKinkPorts.OuterTorus N :=
  letI : Nonempty (FiniteKinkPorts.OuterTorus N) :=
    ⟨coreTorus sign k N (0,0) (by simpa using (ExplicitFiniteGeneratorTubes.radius_pos sign k).le)⟩
  Function.invFun (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => N) k) p

theorem coreAttachInverse_left {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
    (a : FiniteKinkPorts.OuterTorus N) :
    coreAttachInverse sign k N (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => N) k a) = a := by
  letI : Nonempty (FiniteKinkPorts.OuterTorus N) := ⟨a⟩
  exact Function.leftInverse_invFun (CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap sign (fun _ => N) k).injective a

def coreBlockReadout {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
    (p : FiniteKinkPlumbing.Space sign) : ℂ × ℂ :=
  let a := coreAttachInverse sign k N p
  (⟨((AddCircle.equivIco (1 : ℝ) 0) ((FiniteOuterCoordinates.circleCoordinate N) a.1) : ℝ),0⟩,
    (ExplicitFiniteGeneratorTubes.radius sign k/normalRadius) • (a.2 : ℂ))

theorem coreBlockReadout_normalized {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (ht : 0 ≤ q.1.re ∧ q.1.re < 1)
    (hc : q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k) :
    coreBlockReadout sign k N (pieceMap C N q) = q := by
  obtain ⟨a,ha,hζ,he⟩ := pieceMap_trace C N q hq hc.1 hc.2
  rw [he]
  unfold coreBlockReadout
  rw [coreAttachInverse_left]
  dsimp only
  rw [ha,Homeomorph.apply_symm_apply]
  rw [AddCircle.equivIco_coe_eq (by simpa using ht)]
  apply Prod.ext
  · apply Complex.ext
    · rfl
    · exact hc.1.symm
  · rw [hζ,smul_smul]
    have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
    have he : (ExplicitFiniteGeneratorTubes.radius sign k/normalRadius)*
        (normalRadius/ExplicitFiniteGeneratorTubes.radius sign k) = 1 := by
      field_simp
    rw [he,one_smul]

theorem coreBlockReadout_left {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hc : q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k) :
    coreBlockReadout sign k N (pieceMap C N q) = phaseReduce q := by
  have hh := coreBlockReadout_normalized C N (phaseReduce q) ((phaseReduce_parent q).mpr hq)
    ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ hc
  simpa only [pieceMap_phaseReduce] using hh

/-- The local within-piece injection now needs only actual branch conditions, not angular inputs. -/
theorem actual_local_inj {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hc : ¬(q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hc' : ¬(q'.1.im = 0 ∧ ‖q'.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hlo : T.coordinates.η ≤ q.1.re) (hhi : q.1.re ≤ 1/2-T.coordinates.η)
    (hlo' : T.coordinates.η ≤ q'.1.re) (hhi' : q'.1.re ≤ 1/2-T.coordinates.η)
    (heq : pieceMap T.coordinates N q = pieceMap T.coordinates N q') : q = q' :=
  same_local_inj T.coordinates N q q' hq hq'
    (parent_noncore_depth T.coordinates q hq hc) (parent_noncore_depth T.coordinates q' hq' hc')
    hlo hhi hlo' hhi' heq

end Poincare4D.ParentCollarLead.PCA2
