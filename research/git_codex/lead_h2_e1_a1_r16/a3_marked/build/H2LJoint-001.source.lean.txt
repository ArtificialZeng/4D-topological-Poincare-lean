import H2LSideNecessity
import H2LReshape
import A3RResidual

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F B2S
open CompactTriadInterface (CollaredFace)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {B X : ℕ → RelTriad U}

/-- Frontier incidence holds on the marked port as a geometric statement
without taking any rounded inputs. -/
theorem canonical_frontier (O : AnchoredOutput seed) (i : ℕ) :
    frontier (canonicalY O i).carrier ⊆ (canonicalY O i).boundary ∧
    frontier (canonicalQ O i).carrier ⊆ (canonicalQ O i).boundary := by
  rw [(canonical_intrinsic O i).1,(canonical_intrinsic O i).2.1]
  exact ⟨subset_union_left,subset_union_left⟩

theorem canonical_face_residents (O : AnchoredOutput seed) (i : ℕ) :
    ((canonicalY O i).lower.Nonempty ∧ (canonicalY O i).upper.Nonempty) ∧
    ((canonicalQ O i).lower.Nonempty ∧ (canonicalQ O i).upper.Nonempty) :=
  ⟨a3_marked_residents (canonical_sides_nonempty O i).1,
    a3_marked_residents (canonical_sides_nonempty O i).2.1⟩

/-- Any A3 implication on the literal marked port is vacuous. Its Q family
cannot be supplied even at one index. -/
theorem canonical_no_joint (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    ¬ ∃ (Y : ∀ i, RoundedInput ((canonicalLayout O B X).Yplus i))
        (Q : ∀ i, RoundedInput ((canonicalLayout O B X).Qplus i)),
        A3Target (canonicalLayout O B X) Y Q := by
  rintro ⟨_,Q,_⟩
  exact (canonicalQ_no_roundedInput O).false (Q 0)

theorem canonicalQ_no_R3 (O : AnchoredOutput seed) :
    IsEmpty (Σ D : BoundaryData (canonicalQ O 0), AdmissibleInputR3 D) :=
  ⟨fun A => (canonicalQ_no_boundaryData O).false A.1⟩

/-- An open geometric input to the reshape route. The actual faces must
have collars in one atlas, with the protected bands of that same germ
and an interior middle-height point outside the side band. -/
structure MarkedCollarSupply (Z : RelTriad U) where
  piece : CorneredPiece Z.carrier
  lower : letI := piece.charts; CollaredFace Z.carrier {x | x.val ∈ Z.lower}
  upper : letI := piece.charts; CollaredFace Z.carrier {x | x.val ∈ Z.upper}
  side : letI := piece.charts; CollaredFace Z.carrier {x | x.val ∈ Z.side}
  side_nonempty : Z.side.Nonempty
  germ : A3ProductGerm Z
  bands : A3ProtectedBands germ
  seed : W U
  seed_inside : seed ∈ interior Z.carrier
  seed_mid : germ.height seed ∈ Ioo bands.δ (1-bands.δ)
  seed_off_side : seed ∉ bands.side

namespace MarkedCollarSupply

theorem rounded {Z : RelTriad U} (S : MarkedCollarSupply Z) :
    ∃ R : RoundedInput Z, Nonempty (AdmissibleInputR3 R.boundaryData) ∧
      S.seed ∈ interior Z.carrier \ closure R.boundaryData.N :=
  roundedInput_of_protected_bands S.bands S.piece S.lower S.upper S.side S.side_nonempty
    S.seed S.seed_inside S.seed_mid S.seed_off_side

end MarkedCollarSupply

/-- Exact joint reduction on one reshaped layout. The frozen A2 carriers
and A3 marked carriers are the same objects in this conclusion. -/
theorem a2_a3_of_reshaped_bands (M : ∀ i, SlabPreservingMotion O B X i)
    (L : Layout (canonicalWindows O)) (h : ReshapedCarriers M L)
    (GY : ∀ i, MarkedCollarSupply (L.Yplus i)) (GQ : ∀ i, MarkedCollarSupply (L.Qplus i)) :
    A2TargetR2 L (reshapedSlabs O B X L) (fun i => reshapedPush (M i) L) ∧
    ∃ (Y : ∀ i, RoundedInput (L.Yplus i)) (Q : ∀ i, RoundedInput (L.Qplus i)),
      A3Target L Y Q ∧
      (∀ i, Nonempty (AdmissibleInputR3 (Y i).boundaryData) ∧
        (GY i).seed ∈ interior (L.Yplus i).carrier \ closure (Y i).boundaryData.N) ∧
      (∀ i, Nonempty (AdmissibleInputR3 (Q i).boundaryData) ∧
        (GQ i).seed ∈ interior (L.Qplus i).carrier \ closure (Q i).boundaryData.N) := by
  choose Y hY using fun i => (GY i).rounded
  choose Q hQ using fun i => (GQ i).rounded
  exact ⟨a2_of_reshaped_carriers M L h,Y,Q,
    a3Target_of_protected_bands L Y Q (fun i => (GY i).bands) (fun i => (GQ i).bands),hY,hQ⟩

end Poincare4D.H2L
