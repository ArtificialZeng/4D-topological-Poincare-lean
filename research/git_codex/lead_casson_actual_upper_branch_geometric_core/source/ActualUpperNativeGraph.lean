import ActualRelativeUpperSixNullity
import Poincare4D.FiniteParentTraceHomotopy

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology.Homotopy (StrongDeformationRetract)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkCoreGraph FiniteKinkParentReplacement
open CassonDesignRealization.ArbitraryTree (nodeBlock block disjoint_regions isClosedEmbedding_nodeBlock)
open Thm51Rows34 (InternalTower)

private def composeRetract {X : Type} [TopologicalSpace X] {A : Set X} {B : Set A}
    (D : StrongDeformationRetract A) (E : StrongDeformationRetract B) :
    StrongDeformationRetract ((Subtype.val : A → X) '' B) := by
  let i : C(A,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let r : C(X,((Subtype.val : A → X) '' B)) :=
    ⟨fun x => ⟨(E.retraction (D.retraction x)).val.val, ⟨_,(E.retraction (D.retraction x)).property,rfl⟩⟩,
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        (E.retraction.continuous.comp D.retraction.continuous))).subtype_mk _⟩
  let H := (ContinuousMap.Homotopy.refl i).comp (E.homotopy.toHomotopy.compContinuousMap D.retraction)
  let H' : (((ContinuousMap.id X).restrict A).comp D.retraction).Homotopy
      (((ContinuousMap.id X).restrict ((Subtype.val : A → X) '' B)).comp r) :=
    H.cast (ContinuousMap.ext fun _ => rfl) (ContinuousMap.ext fun _ => rfl)
  refine ⟨r,⟨D.homotopy.toHomotopy.trans H',?_⟩⟩
  intro t x hx
  obtain ⟨a,ha,rfl⟩ := hx
  have hD : D.retraction a.val = a := Subtype.ext (D.retraction_eq a.property)
  change (D.homotopy.toHomotopy.trans H') (t,a.val) = a.val
  simp only [ContinuousMap.Homotopy.trans_apply]
  split
  · exact D.homotopy_fixed_on _ a.property
  · change (E.homotopy (_,D.retraction a.val)).val = a.val
    rw [hD, E.homotopy_fixed_on _ ha]

variable {n : ℕ}

/-- The literal finite pinched interval inside the actual signed block. -/
def nativeBlockGraph (sign : Fin n → Bool) : Set (FiniteKinkPlumbing.Space sign) :=
  (Subtype.val : CoreImage sign → FiniteKinkPlumbing.Space sign) '' graphSet sign

theorem nativeBlockGraph_eq_range (sign : Fin n → Bool) :
    nativeBlockGraph sign = range (inclusion sign) := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨(intervalQuotientHomeomorph sign).symm ⟨a,ha⟩,?_⟩
    change ((intervalQuotientHomeomorph sign) ((intervalQuotientHomeomorph sign).symm ⟨a,ha⟩)).val.val = a.val
    rw [Homeomorph.apply_symm_apply]
  · rintro ⟨q,rfl⟩
    exact ⟨_,(intervalQuotientHomeomorph sign q).property,rfl⟩

theorem isClosedEmbedding_nativeBlockGraph (sign : Fin n → Bool) :
    IsClosedEmbedding (inclusion sign) :=
  (inclusion sign).continuous.isClosedEmbedding
    (Function.LeftInverse.injective (FiniteParentTraceHomotopy.projection_inclusion sign))

def nativeBlockGraphRetract (sign : Fin n → Bool) : StrongDeformationRetract (nativeBlockGraph sign) :=
  composeRetract (FiniteKinkRetraction.strongDeformationRetractActualCore sign)
    (strongDeformationRetractGraph sign)

variable (T : LevelTree) (v : Vertex T 6)

def rootGraph : Set (Branch T v 0) :=
  (branchRootHomeomorph T v) '' nativeBlockGraph (T.sign 6 v)

def rootGraphMap : C(PinchedInterval (T.kinkCount 6 v),Branch T v 0) :=
  (branchRootHomeomorph T v : C(FiniteKinkPlumbing.Space (T.sign 6 v),Branch T v 0)).comp
    (inclusion (T.sign 6 v))

theorem rootGraph_eq_range : rootGraph T v = range (rootGraphMap T v) := by
  rw [rootGraph, nativeBlockGraph_eq_range, ← range_comp]
  rfl

theorem isClosedEmbedding_rootGraphMap : IsClosedEmbedding (rootGraphMap T v) :=
  (branchRootHomeomorph T v).isClosedEmbedding.comp
    (isClosedEmbedding_nativeBlockGraph (T.sign 6 v))

def rootGraphRetract : StrongDeformationRetract (rootGraph T v) :=
  (nativeBlockGraphRetract (T.sign 6 v)).homeomorphImage (branchRootHomeomorph T v)

theorem rootGraphRetract_fixed (t : I) (q : PinchedInterval (T.kinkCount 6 v)) :
    (rootGraphRetract T v).homotopy (t,rootGraphMap T v q) = rootGraphMap T v q :=
  (rootGraphRetract T v).homotopy_fixed_on t ((rootGraph_eq_range T v).symm ▸ mem_range_self q)

variable {T v}

def branchBlockGraph {j k : ℕ} (h : j ≤ k) (w : BranchVertex T v j) :
    C(PinchedInterval (T.kinkCount (6+j) w.val),Branch T v k) :=
  (branchBlock T v h w).comp (inclusion (T.sign (6+j) w.val))

theorem isClosedEmbedding_branchBlockGraph {j k : ℕ} (h : j ≤ k) (w : BranchVertex T v j) :
    IsClosedEmbedding (branchBlockGraph h w) := by
  have hi : Function.Injective (branchBlock T v h w) := fun _ _ e =>
    (isClosedEmbedding_nodeBlock T (6+j) w.val).injective
      (congrArg (fun x : Branch T v k => x.val.val) e)
  exact ((branchBlock T v h w).continuous.isClosedEmbedding hi).comp
    (isClosedEmbedding_nativeBlockGraph (T.sign (6+j) w.val))

/-- All original block graphs at a selected level, before adding connecting edges. -/
def branchLayerGraphs {j k : ℕ} (h : j ≤ k) :
    C((Σ w : BranchVertex T v j, PinchedInterval (T.kinkCount (6+j) w.val)),Branch T v k) :=
  ⟨fun x => branchBlockGraph h x.1 x.2, continuous_sigma fun w => (branchBlockGraph h w).continuous⟩

theorem isClosedEmbedding_branchLayerGraphs {j k : ℕ} (h : j ≤ k) :
    IsClosedEmbedding (branchLayerGraphs (T := T) (v := v) h) := by
  classical
  apply (branchLayerGraphs h).continuous.isClosedEmbedding
  rintro ⟨w,p⟩ ⟨u,q⟩ he
  have hu : w = u := by
    apply Subtype.ext
    by_contra hne
    have hp : nodeBlock T (6+j) w.val (inclusion _ p) =
        nodeBlock T (6+j) u.val (inclusion _ q) :=
      congrArg (fun x : Branch T v k => x.val.val) he
    exact disjoint_left.mp (disjoint_regions T (6+j) hne)
      ⟨block _ (inclusion _ p),rfl⟩ ⟨block _ (inclusion _ q),hp.symm⟩
  subst u
  exact congrArg (Sigma.mk w) ((isClosedEmbedding_branchBlockGraph h w).injective he)


end Poincare4D.ActualMitosis
