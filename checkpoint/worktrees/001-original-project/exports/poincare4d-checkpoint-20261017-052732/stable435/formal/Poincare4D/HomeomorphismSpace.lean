import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# A complete metric model for homeomorphisms of a compact metric space

A homeomorphism is represented by its forward and inverse continuous maps.
The two inverse equations define a closed subset of the product of the
complete sup-metric function spaces. Completeness is derived from compactness
of `X`; it is not an extra assumption on this space of homeomorphisms.
-/

noncomputable section

open Set Metric

namespace Poincare4D.HomeomorphismSpace

universe u

variable (X : Type u) [MetricSpace X] [CompactSpace X]

/-- The inverse equations, in the product of continuous self-map spaces. -/
def inversePairSet : Set (C(X, X) × C(X, X)) :=
  {p | p.1.comp p.2 = ContinuousMap.id X ∧ p.2.comp p.1 = ContinuousMap.id X}

/-- Both inverse equations are closed because composition is jointly continuous. -/
theorem isClosed_inversePairSet : IsClosed (inversePairSet X) := by
  exact (isClosed_eq (continuous_fst.compCM continuous_snd) continuous_const).inter
    (isClosed_eq (continuous_snd.compCM continuous_fst) continuous_const)

/-- Continuous self-maps paired with their actual continuous inverse. -/
abbrev InversePair := inversePairSet X

/-- Compactness supplies completeness of `X` and hence the continuous-map space. -/
instance instCompleteSpaceInversePair : CompleteSpace (InversePair X) :=
  (isClosed_inversePairSet X).isComplete.completeSpace_coe

/-- The inverse-pair model is a Baire space with its inherited complete metric. -/
instance instBaireSpaceInversePair : BaireSpace (InversePair X) := inferInstance

variable {X}

/-- Recover an actual homeomorphism from the two continuous inverse maps. -/
def toHomeomorph (p : InversePair X) : X ≃ₜ X where
  toFun := p.1.1
  invFun := p.1.2
  left_inv x := congrArg (fun f : C(X, X) => f x) p.2.2
  right_inv x := congrArg (fun f : C(X, X) => f x) p.2.1
  continuous_toFun := p.1.1.continuous
  continuous_invFun := p.1.2.continuous

omit [CompactSpace X] in
@[simp] theorem toHomeomorph_apply (p : InversePair X) (x : X) :
    toHomeomorph p x = p.1.1 x := rfl

omit [CompactSpace X] in
@[simp] theorem toHomeomorph_symm_apply (p : InversePair X) (x : X) :
    (toHomeomorph p).symm x = p.1.2 x := rfl

/-- Every homeomorphism gives a point of the complete inverse-pair space. -/
def ofHomeomorph (e : X ≃ₜ X) : InversePair X :=
  ⟨((e : C(X, X)), (e.symm : C(X, X))),
    e.toContinuousMap_comp_symm, e.symm_comp_toContinuousMap⟩

omit [CompactSpace X] in
@[simp] theorem toHomeomorph_ofHomeomorph (e : X ≃ₜ X) :
    toHomeomorph (ofHomeomorph e) = e := by
  ext x
  rfl

omit [CompactSpace X] in
@[simp] theorem ofHomeomorph_toHomeomorph (p : InversePair X) :
    ofHomeomorph (toHomeomorph p) = p := by
  apply Subtype.ext
  rfl

/-- No homeomorphisms are added or lost by the inverse-pair representation. -/
def homeomorphEquiv : InversePair X ≃ (X ≃ₜ X) where
  toFun := toHomeomorph
  invFun := ofHomeomorph
  left_inv := ofHomeomorph_toHomeomorph
  right_inv := toHomeomorph_ofHomeomorph

/-- The identity witnesses nonemptiness, including for an empty underlying space. -/
def identityPair : InversePair X := ofHomeomorph (Homeomorph.refl X)

instance instInhabitedInversePair : Inhabited (InversePair X) := ⟨identityPair⟩

/-- The inherited product metric controls the forward maps uniformly. -/
theorem dist_forward_apply_le (p q : InversePair X) (x : X) :
    dist (toHomeomorph p x) (toHomeomorph q x) ≤ dist p q := by
  exact (ContinuousMap.dist_apply_le_dist x).trans (le_max_left _ _)

/-- It simultaneously controls the inverse maps uniformly. -/
theorem dist_inverse_apply_le (p q : InversePair X) (x : X) :
    dist ((toHomeomorph p).symm x) ((toHomeomorph q).symm x) ≤ dist p q := by
  exact (ContinuousMap.dist_apply_le_dist x).trans (le_max_right _ _)

omit [CompactSpace X] in
/-- The forward coordinate is continuous in the inherited complete metric. -/
theorem continuous_forward : Continuous (fun p : InversePair X => p.1.1) :=
  continuous_fst.comp continuous_subtype_val

omit [CompactSpace X] in
/-- The inverse coordinate is continuous in that same metric. -/
theorem continuous_inverse : Continuous (fun p : InversePair X => p.1.2) :=
  continuous_snd.comp continuous_subtype_val

/-- Inverse pairs that fix every point outside a specified support region. -/
def fixedOutsideSet (K : Set X) : Set (InversePair X) :=
  {p | ∀ x ∉ K, toHomeomorph p x = x}

omit [CompactSpace X] in
/-- Fixing prescribed points is a closed constraint; even closure of `K` is unnecessary. -/
theorem isClosed_fixedOutsideSet (K : Set X) : IsClosed (fixedOutsideSet K) := by
  simp only [fixedOutsideSet, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_eval_const x : Continuous (fun f : C(X, X) => f x)).comp
      continuous_forward) continuous_const

/-- The complete metric subspace with homeomorphisms supported in `K`. -/
abbrev SupportedInversePair (K : Set X) := fixedOutsideSet K

instance instCompleteSpaceSupportedInversePair (K : Set X) :
    CompleteSpace (SupportedInversePair K) :=
  (isClosed_fixedOutsideSet K).isComplete.completeSpace_coe

instance instBaireSpaceSupportedInversePair (K : Set X) :
    BaireSpace (SupportedInversePair K) := inferInstance

instance instInhabitedSupportedInversePair (K : Set X) :
    Inhabited (SupportedInversePair K) :=
  ⟨⟨identityPair, fun _ _ => rfl⟩⟩

/-- The supported model produces an actual homeomorphism fixing the required points. -/
def supportedToHomeomorph {K : Set X} (p : SupportedInversePair K) : X ≃ₜ X :=
  toHomeomorph p.1

omit [CompactSpace X] in
@[simp] theorem supportedToHomeomorph_apply_of_notMem {K : Set X}
    (p : SupportedInversePair K) {x : X} (hx : x ∉ K) :
    supportedToHomeomorph p x = x := p.2 x hx

omit [CompactSpace X] in
/-- The inverse automatically has the same support condition. -/
@[simp] theorem supportedToHomeomorph_symm_apply_of_notMem {K : Set X}
    (p : SupportedInversePair K) {x : X} (hx : x ∉ K) :
    (supportedToHomeomorph p).symm x = x := by
  apply (supportedToHomeomorph p).injective
  rw [Homeomorph.apply_symm_apply, supportedToHomeomorph_apply_of_notMem p hx]

end Poincare4D.HomeomorphismSpace
