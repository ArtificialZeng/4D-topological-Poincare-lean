import R11FFrame
import R11FModel
import R11FActualDisk

noncomputable section

namespace Poincare4D.R11F

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition FiniteBranchingPlumbingTower Consumers
open Section10Skeleton H2R5Port H2R5PortBridge
open Poincare4D.H2R5 (BlueprintR21)
open Poincare4D.H3 Poincare4D.H456
open ReferenceWhitneyIsotopy
open ActualAdaptedWhitneyMove (standard_intersection standard_points_distinct)

def modelPair : AdaptedPair Standard modelD modelA (whitneyPt 4 (-1)) (whitneyPt 4 1) where
  chart := OpenPartialHomeomorph.refl Standard
  η := 1
  eta_pos := one_pos
  room := subset_univ _
  d_read := fun _ _ => Iff.rfl
  a_read := fun _ _ => Iff.rfl
  first := rfl
  second := rfl

/-- Both sheets have exactly two genuine intersection points. The endpoint
move on the model removes both and is non-identity. -/
theorem model_pair_removed :
    ∃ m : PairMove modelPair, m.motion 1 '' modelD ∩ modelA = ∅ ∧
      m.motion 1 (whitneyPt 4 (-1)) ≠ whitneyPt 4 (-1) := by
  obtain ⟨m⟩ := pairMove_nonempty modelPair
  have hr : m.motion 1 '' modelD ∩ modelA = ∅ := by
    rw [m.result, standard_intersection, sdiff_self]
  refine ⟨m,hr,?_⟩
  intro h
  have hm := m.pair_in.1
  have hp : whitneyPt 4 (-1) ∈ m.motion 1 '' modelD ∩ modelA :=
    ⟨⟨_,hm.1,h⟩,hm.2⟩
  simp [hr] at hp

/-- The nondegenerate reference disk attaches along the whole two-sheet boundary
and has a positive-radius embedded normal product. -/
theorem model_marked_disk_embedded :
    ∃ e : (ℂ × ℂ) ≃ₜ Standard,
      (fun z : ℂ => e (z,0)) '' closedBall 0 1 = referenceDisk ∧
      (fun z : ℂ => e (z,0)) '' sphere 0 1 = referenceDisk ∩ (modelD ∪ modelA) ∧
      (∀ z w : ℂ, coordN (e (z,w)) 2 = w.re ∧ coordN (e (z,w)) 3 = w.im) ∧
      IsClosedEmbedding (fun z : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
        e (z.1.val,z.2.val)) := by
  obtain ⟨e,hcore,hfront,hnormal⟩ := reference_disk_model
  refine ⟨e,hcore,hfront,hnormal,?_⟩
  exact (e.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).isClosedEmbedding
    (fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst (e.injective h)))
      (Subtype.ext (congrArg Prod.snd (e.injective h))))

theorem repeated_endpoint_rejected {S : Type} [TopologicalSpace S] [T2Space S]
    (D A : Set S) (p : S) : IsEmpty (AdaptedPair S D A p p) :=
  ⟨fun c => (pairMove_nonempty c).elim (fun m => m.distinct rfl)⟩

theorem PairMove.first_moves {S : Type} [TopologicalSpace S]
    {D A : Set S} {p q : S} {c : AdaptedPair S D A p q} (m : PairMove c) :
    m.motion 1 p ≠ p := by
  intro he
  have h : p ∈ m.motion 1 '' D ∩ A := ⟨⟨p,m.pair_in.1.1,he⟩,m.pair_in.1.2⟩
  rw [m.result] at h
  exact h.2 (mem_insert _ _)

theorem PairMove.first_in_support {S : Type} [TopologicalSpace S]
    {D A : Set S} {p q : S} {c : AdaptedPair S D A p q} (m : PairMove c) :
    p ∈ m.support := by
  by_contra hp
  exact m.first_moves (m.fixed 1 p hp)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Q : JointExportR4 B} (Pk : PackageR4 B Q)

theorem bPair_physical_distinct (i : ℕ) (j : Fin (Pk.toR3.T.Bconstructed (i+1)).count) :
    let p := bPair Pk i j
    let b := Pk.toR3.a.bsys (i+1)
    b.d p.k p.first.x ≠ b.d p.k p.second.x := by
  let p := bPair Pk i j
  let b := Pk.toR3.a.bsys (i+1)
  change b.d p.k p.first.x ≠ b.d p.k p.second.x
  intro hp
  have hx : p.first.x = p.second.x := by
    apply ((B.core.raw.Bhandles (i+1)).descending_emb p.k).injective
    apply Subtype.ext
    apply (b.casson.map 1).injective
    rw [← b.d_eq p.k p.first.x, ← b.d_eq p.k p.second.x, hp]
  have hy : p.first.y = p.second.y := by
    apply ((B.core.raw.Bhandles (i+1)).ascending_emb p.j).injective
    apply Subtype.ext
    rw [← b.a_eq p.j p.first.y, ← b.a_eq p.j p.second.y]
    apply congrArg Subtype.val
    exact p.first.equal.symm.trans (hp.trans p.second.equal)
  apply p.distinct
  generalize p.first = f at hx hy ⊢
  generalize p.second = g at hx hy ⊢
  cases f
  cases g
  cases hx
  cases hy
  rfl

theorem actualAscending_injective (i : ℕ) (a : AIndex Pk.toR3.T i) :
    Injective (ascending Pk.toR3.T i a) := by
  let T := Pk.toR3.T
  have h : Function.Injective (inc (T.M1 i) (T.M2 i) (T.M1inM2 i)) := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : T.M2 i => z.val) he)
  apply h.comp
  cases a with
  | inl k =>
    intro x y he
    apply ((B.core.raw.Xhandles i).ascending_emb k).injective
    exact Subtype.ext (congrArg (fun z : T.M1 i => z.val) he)
  | inr a =>
    cases a with
    | inl c =>
      intro x y he
      apply Subtype.ext
      exact (Pk.toR3.a.xsys i).pushPlus_embedding.injective he
    | inr c =>
      intro x y he
      apply Subtype.ext
      exact (Pk.toR3.a.xsys i).pushMinus_embedding.injective he

theorem xPair_physical_distinct (i : ℕ) (j : Fin (Pk.toR3.X.XT i).count) :
    let p := xPair Pk i j
    Pk.toR3.N.descending i p.k p.first.d ≠ Pk.toR3.N.descending i p.k p.second.d := by
  let p := xPair Pk i j
  change Pk.toR3.N.descending i p.k p.first.d ≠ Pk.toR3.N.descending i p.k p.second.d
  intro hp
  have hx : p.first.d = p.second.d := (Pk.toR3.N.embedded i p.k).injective hp
  have hy : p.first.ap = p.second.ap :=
    actualAscending_injective Pk i p.a (p.first.equal.symm.trans (hp.trans p.second.equal))
  apply p.distinct
  generalize p.first = f at hx hy ⊢
  generalize p.second = g at hx hy ⊢
  cases f
  cases g
  cases hx
  cases hy
  rfl

section Extensions
variable (Ho : H4OutputR4 Pk) (d : SelectedDisks Pk Ho) (m : CompatibleExtensions Pk Ho d)

/-- A nonempty active B tower forces a genuine physical action in W. -/
theorem original_b_extension_moves_hit (i : ℕ)
    (j : Fin (Pk.toR3.T.Bconstructed (i+1)).count) :
    let p := bPair Pk i j
    let x := (Pk.toR3.a.bsys (i+1)).d p.k p.first.x
    (m.b.side.whitney (i+1)).map 1 x.val ≠ x.val := by
  let a := makeBMoves Pk Ho d.b i j
  let p := bPair Pk i j
  let x := (Pk.toR3.a.bsys (i+1)).d p.k p.first.x
  change (m.b.side.whitney (i+1)).map 1 x.val ≠ x.val
  rw [m.b.agree i j 1 x a.first_in_support]
  exact fun h => a.first_moves (Subtype.ext h)

/-- A nonempty active X tower also forces a genuine physical action in W. -/
theorem original_x_extension_moves_hit (i : ℕ)
    (j : Fin (Pk.toR3.X.XT i).count) :
    let p := xPair Pk i j
    let x := Pk.toR3.N.descending i p.k p.first.d
    (m.x.side.Xmove i).map 1 x.val ≠ x.val := by
  let a := makeXMoves Pk Ho d.x i j
  let p := xPair Pk i j
  let x := Pk.toR3.N.descending i p.k p.first.d
  change (m.x.side.Xmove i).map 1 x.val ≠ x.val
  rw [m.x.agree i j 1 x a.first_in_support]
  exact fun h => a.first_moves (Subtype.ext h)

end Extensions

section Return
variable {S₀ S₁ : Set (W U)} {T : LevelTree}
  {ρ : ThreadingRequestR3 R S₀ S₁ T} (c : ReturnedChartR3 ρ)

/-- Any supplied actual return has a nonempty collar with two genuinely
distinct normal-coordinate reads over a single original root point. -/
theorem actual_returned_mark_nonconstant :
    ∃ z z' : ThreadingContract.CompactHandle T ρ.radius,
      z.1 = z'.1 ∧ (z.2 : ℂ) = 0 ∧ (z'.2 : ℂ) ≠ 0 ∧
      ρ.targetFrame.framed.cut < ‖(z.1 : ℂ)‖ ∧
      c.returned.chart z ≠ c.returned.chart z' := by
  have hR : 0 < rootR T := FiniteKinkPorts.outerRadius_pos _
  let x : closedBall (0 : ℂ) (rootR T) :=
    ⟨(rootR T : ℂ), by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]⟩
  let y : closedBall (0 : ℂ) ρ.radius :=
    ⟨(ρ.radius : ℂ), by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ.radius_ok.1]⟩
  have hy : (y : ℂ) ≠ 0 := by simp [y, ρ.radius_ok.1.ne']
  refine ⟨(x,zeroNormal _ ρ.radius_ok.1.le),(x,y),rfl,rfl,hy,?_,?_⟩
  · change ρ.targetFrame.framed.cut < ‖(rootR T : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    exact ρ.targetFrame.framed.cut_lt
  · intro h
    apply hy
    exact (congrArg (fun z : ThreadingContract.CompactHandle T ρ.radius => (z.2 : ℂ))
      (c.returned.embedding.injective h)).symm
end Return

end Poincare4D.R11F
