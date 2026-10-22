import Poincare4D.FiniteKinkCoreFibers
import Poincare4D.GlobalPlumbingPushOff

/-! Genuine bounded normal displacement on the entire finite-kink source
disk. The joint map is pasted on the same actual closed pieces as the core;
no intersection, framing, or desired count is supplied as data. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteNormalPushOff
open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane portRadius normalRadius)
open GlobalPlumbingCore (normalZero)
open GlobalPlumbingPushOff (NormalDisk localSheet)
open FiniteKinkCore
open FiniteKinkPorts (Label)
variable {n : ℕ}

def outsidePush (sign : Fin n → Bool) (w : NormalDisk) (x : outerPiece n) :
    FiniteKinkPlumbing.Space sign :=
  FiniteKinkPlumbing.outsideInclusion sign (⟨(x.1 : Plane), x.2⟩, w)

def holePush (sign : Fin n → Bool) (a : Label n) (w : NormalDisk) (x : holePiece a) :
    FiniteKinkPlumbing.Space sign :=
  FiniteKinkPlumbing.localInclusion sign a.1
    (localSheet (sign a.1) a.2 (holeCoordinate a x) w)

theorem outsidePush_eq_holePush (sign : Fin n → Bool) (a : Label n) (w : NormalDisk)
    (x : SourceDisk n) (ho : x ∈ outerPiece n) (hh : x ∈ holePiece a) :
    outsidePush sign w ⟨x, ho⟩ = holePush sign a w ⟨x, hh⟩ := by
  let z : sphere (0 : Plane) portRadius :=
    ⟨(x : Plane) - FiniteKinkPorts.center a, by
      rw [mem_sphere_zero_iff_norm, ← dist_eq_norm]
      exact outer_hole_radius a ho hh⟩
  have hlocal : GlobalSelfPlumbing.localPorts (sign a.1) (a.2, z, w) =
      localSheet (sign a.1) a.2 (holeCoordinate a ⟨x, hh⟩) w := by
    rcases a with ⟨k, b⟩
    cases b <;> rfl
  have hout : FiniteKinkPorts.outsidePort ⟨a, (z, w)⟩ = (⟨(x : Plane), ho⟩, w) := by
    apply Prod.ext
    · apply Subtype.ext
      change FiniteKinkPorts.center a + ((x : Plane) - FiniteKinkPorts.center a) = _
      abel
    · rfl
  have h := FiniteKinkPlumbing.port_coherence sign ⟨a, (z, w)⟩
  rw [hlocal, hout] at h
  exact h.symm

def jointPiece (n : ℕ) (i : Option (Label n)) : Set (SourceDisk n × NormalDisk) :=
  Prod.fst ⁻¹' closedPiece n i

def jointPieceMap (sign : Fin n → Bool) :
    ∀ i, C(jointPiece n i, FiniteKinkPlumbing.Space sign)
  | none => ⟨fun p => outsidePush sign p.1.2 ⟨p.1.1, p.2⟩,
      (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).continuous.comp
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val))⟩
  | some a => ⟨fun p => holePush sign a p.1.2 ⟨p.1.1, p.2⟩,
      (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign a.1).continuous.comp
        ((GlobalPlumbingPushOff.continuous_localSheet (sign a.1) a.2).comp
          (((continuous_holeCoordinate a).comp
            ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
              (continuous_snd.comp continuous_subtype_val)))⟩

theorem jointPieceMap_compatible (sign : Fin n → Bool) (i j : Option (Label n))
    (p : SourceDisk n × NormalDisk) (hi : p ∈ jointPiece n i) (hj : p ∈ jointPiece n j) :
    jointPieceMap sign i ⟨p, hi⟩ = jointPieceMap sign j ⟨p, hj⟩ := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some a => exact outsidePush_eq_holePush sign a p.2 p.1 hi hj
  | some a =>
    cases j with
    | none => exact (outsidePush_eq_holePush sign a p.2 p.1 hj hi).symm
    | some b =>
      by_cases hab : a = b
      · subst b; rfl
      · exact (disjoint_left.mp (disjoint_holePieces n hab) hi hj).elim

theorem jointPiece_cover (n : ℕ) : ⋃ i, jointPiece n i = univ := by
  apply eq_univ_of_forall
  intro p
  have hp : p.1 ∈ ⋃ i, closedPiece n i := by rw [closedPiece_cover]; trivial
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  exact mem_iUnion.mpr ⟨i, hi⟩

theorem isClosed_jointPiece (n : ℕ) (i : Option (Label n)) : IsClosed (jointPiece n i) :=
  (isClosed_closedPiece n i).preimage continuous_fst

def jointPush (sign : Fin n → Bool) : C(SourceDisk n × NormalDisk, FiniteKinkPlumbing.Space sign) :=
  ContinuousMap.liftClosedCover (jointPiece n) (jointPieceMap sign) (jointPieceMap_compatible sign)
    (jointPiece_cover n) (isClosed_jointPiece n) (locallyFinite_of_finite _)

theorem jointPush_on_piece (sign : Fin n → Bool) (i : Option (Label n)) (p : jointPiece n i) :
    jointPush sign p.1 = jointPieceMap sign i p :=
  ContinuousMap.liftClosedCover_coe (S := jointPiece n) (φ := jointPieceMap sign)
    (hφ := jointPieceMap_compatible sign) (hcov := jointPiece_cover n)
    (hclosed := isClosed_jointPiece n) (hfinite := locallyFinite_of_finite _) (i := i) p

def pushOff (sign : Fin n → Bool) (w : NormalDisk) : C(SourceDisk n, FiniteKinkPlumbing.Space sign) :=
  (jointPush sign).comp ⟨fun x => (x, w), continuous_id.prodMk continuous_const⟩

theorem pushOff_on_outerPiece (sign : Fin n → Bool) (w : NormalDisk) (x : outerPiece n) :
    pushOff sign w x.1 = outsidePush sign w x :=
  jointPush_on_piece sign none ⟨(x.1, w), x.2⟩

theorem pushOff_on_holePiece (sign : Fin n → Bool) (a : Label n) (w : NormalDisk)
    (x : holePiece a) : pushOff sign w x.1 = holePush sign a w x :=
  jointPush_on_piece sign (some a) ⟨(x.1, w), x.2⟩

@[simp] theorem pushOff_zero (sign : Fin n → Bool) (x : SourceDisk n) :
    pushOff sign normalZero x = coreDisk sign x := by
  rcases source_cases x with ho | ⟨a, ha⟩
  · rw [pushOff_on_outerPiece sign normalZero ⟨x, ho⟩, core_on_outerPiece sign ⟨x, ho⟩]
    rfl
  · rw [pushOff_on_holePiece sign a normalZero ⟨x, ha⟩, core_on_holePiece sign a ⟨x, ha⟩]
    simp [holePush, holeCore]

theorem pushOff_outerCircle (sign : Fin n → Bool) (w : NormalDisk)
    (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) :
    pushOff sign w ⟨(z : Plane), mem_closedBall_zero_iff.mpr
      (mem_sphere_zero_iff_norm.mp z.2).le⟩ = FiniteKinkPlumbing.outerMark sign (z, w) := by
  have ho : (z : Plane) ∈ FiniteKinkPorts.outsideBase n := FiniteKinkPorts.outer_band_mem_base
    (mem_sphere_zero_iff_norm.mp z.2).le (by
      rw [mem_sphere_zero_iff_norm.mp z.2]
      dsimp [FiniteKinkPorts.bandRadius]
      linarith)
  rw [pushOff_on_outerPiece sign w ⟨_, ho⟩]
  rfl

def sectionPush (sign : Fin n → Bool) (σ : C(SourceDisk n, NormalDisk)) :
    C(SourceDisk n, FiniteKinkPlumbing.Space sign) :=
  (jointPush sign).comp ⟨fun x => (x, σ x), continuous_id.prodMk σ.continuous⟩

@[simp] theorem sectionPush_apply (sign : Fin n → Bool) (σ : C(SourceDisk n, NormalDisk))
    (x : SourceDisk n) : sectionPush sign σ x = pushOff sign (σ x) x := rfl

theorem sectionPush_on_outerPiece (sign : Fin n → Bool) (σ : C(SourceDisk n, NormalDisk))
    (x : outerPiece n) : sectionPush sign σ x.1 = outsidePush sign (σ x.1) x :=
  pushOff_on_outerPiece sign _ x

theorem sectionPush_on_holePiece (sign : Fin n → Bool) (a : Label n)
    (σ : C(SourceDisk n, NormalDisk)) (x : holePiece a) :
    sectionPush sign σ x.1 = holePush sign a (σ x.1) x := pushOff_on_holePiece sign a _ x

theorem sectionPush_eq_core_of_zero (sign : Fin n → Bool) (σ : C(SourceDisk n, NormalDisk))
    (x : SourceDisk n) (hx : (σ x : Plane) = 0) : sectionPush sign σ x = coreDisk sign x := by
  have he : σ x = normalZero := Subtype.ext hx
  simp [he]

theorem sectionPush_outerCircle (sign : Fin n → Bool) (σ : C(SourceDisk n, NormalDisk))
    (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) :
    sectionPush sign σ ⟨(z : Plane), mem_closedBall_zero_iff.mpr
      (mem_sphere_zero_iff_norm.mp z.2).le⟩ =
    FiniteKinkPlumbing.outerMark sign (z, σ ⟨(z : Plane), mem_closedBall_zero_iff.mpr
      (mem_sphere_zero_iff_norm.mp z.2).le⟩) := pushOff_outerCircle sign _ z

end Poincare4D.FiniteNormalPushOff
