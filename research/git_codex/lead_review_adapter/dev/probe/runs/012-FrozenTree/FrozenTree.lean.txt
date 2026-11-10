import IdealOneStepAdapterTarget
import DesignDecompositionTarget

/-!
LEAD-CX-ADAPTER I2(b), phase 1. Definitions and unproved propositions only.
F.G is STANDARD -> IDEAL (the inverse of the sketch's Ξ). No new instance or
SupportedFamily is constructed here: their existence is precisely the target.
The root clause uses the literal standardPoint of rootDecompositionTarget.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.IdealAdapter

open Set Function
open Poincare4D.ActualDesignOpenCharts (toPair)
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters BoundarySphere)
open Poincare4D.ActualDepthDesign (stdPath standardPoint rootN)
open Poincare4D.ActualDesignComplement
open Poincare4D.ActualDesignDecomposition
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open Poincare4D.IdealDesign
open Poincare4D.BingShrinking.Whitehead (stageT)

/-- Path of the original ports, OUTERMOST step first. -/
def vertexPath (T : LevelTree) (d : ℕ) : Vertex T d → List Step :=
  Nat.rec (motive := fun d => Vertex T d → List Step) (fun _ => [])
    (fun d ih w =>
      let v := (T.children d w).1
      let k := (T.children d w).2
      ih v ++ [⟨T.kinkCount d v, k, T.sign d v k⟩]) d

/-- The tree used uniformly over Cantor cells, starting at depth ONE. -/
def treeDesign (T : LevelTree) (e : List Bool) : Set (List Step) :=
  range (vertexPath T (e.length + 1))

def parent (T : LevelTree) (d : ℕ) (w : Vertex T (d + 1)) : Vertex T d :=
  (T.children d w).1

/-- Standard parameter tubes, with exactly the indices used by S3. -/
def standardTube (T : LevelTree) (d : ℕ) (w : Vertex T d) : Set Parameters :=
  range (stdPath T d w)

/-- Reading ideal ambient tubes back in Parameters requires no new choice of charts. -/
def idealTube (T : LevelTree) (d : ℕ) (w : Vertex T d) : Set Parameters :=
  toPair ⁻¹' (pathMap (vertexPath T d w) '' stageT)

def idealTubes (T : LevelTree) (d : ℕ) : Set Parameters := ⋃ w, idealTube T d w

def parameterSupport (T : LevelTree) : Set Parameters :=
  {a | (a.2 : ℂ) ∈ nodeSupport (T.kinkCount 0 (rootVertex T))}

/-- Literal root standard tube of rootDecomposition_holds. -/
def rootStandardTube (T : LevelTree) (d : ℕ) (w : Vertex T d) : Set (BoundarySphere (rootN T)) :=
  range (standardPoint T d w)

def rootIdealTube (T : LevelTree) (d : ℕ) (w : Vertex T d) : Set (BoundarySphere (rootN T)) :=
  rootCoface T '' idealTube T d w

def rootIdealTubes (T : LevelTree) (d : ℕ) : Set (BoundarySphere (rootN T)) :=
  ⋃ w, rootIdealTube T d w

def rootIdealEnds (T : LevelTree) : Set (BoundarySphere (rootN T)) := ⋂ d, rootIdealTubes T d

/-- First-generation HOSTING region; this is larger than the first child tubes. -/
def rootSupport (T : LevelTree) : Set (BoundarySphere (rootN T)) :=
  rootCoface T '' parameterSupport T

/-- Bridge from LevelTree indexing to the existing path-design vocabulary. -/
def treePathDesignTarget : Prop :=
  ∀ T : LevelTree,
    (∀ (d : ℕ) (w : Vertex T d), (vertexPath T d w).length = d) ∧
    (∀ d : ℕ, Injective (vertexPath T d)) ∧
    (∀ (d : ℕ) (w : Vertex T (0 + d)) (x : TorusAmbient),
      pathMap (vertexPath T (0 + d) w) x = relIdeal T 0 d w x) ∧
    IsPathDesign (treeDesign T) ∧
    (∀ e : List Bool, [] ∉ treeDesign T e)

/-- Exact standard-to-ideal input to S3 on Parameters, with normalized finite maps. -/
structure IsParameterAdapter (T : LevelTree) (F : SupportedFamily Parameters Parameters) : Prop where
  source_stages : ∀ d, F.A d = ⋃ w, standardTube T d w
  target_stages : ∀ d, F.S d = idealTubes T d
  tubes : IsTubeData F (parent T) (standardTube T) (idealTube T)
  zero : F.G 0 = Homeomorph.refl Parameters
  off_support : ∀ d a, a ∉ parameterSupport T → F.G d a = a
  deepest : ∀ (d : ℕ) (w : Vertex T d) (a : Parameters),
    toPair (F.G d (stdPath T d w a)) = pathMap (vertexPath T d w) (toPair a)

/-- Exact standard-to-ideal input to S3 in the ORIGINAL root boundary sphere. -/
structure IsRootAdapter (T : LevelTree)
    (F : SupportedFamily (BoundarySphere (rootN T)) (BoundarySphere (rootN T))) : Prop where
  source_stages : ∀ d, F.A d = rootStdTubes T d
  target_stages : ∀ d, F.S d = rootIdealTubes T d
  tubes : IsTubeData F (parent T) (rootStandardTube T) (rootIdealTube T)
  zero : F.G 0 = Homeomorph.refl (BoundarySphere (rootN T))
  off_support : ∀ d x, x ∉ rootSupport T → F.G d x = x

/-- I2(b), UNPROVED. Existence of the supported families is a conclusion. -/
def treeTubeAdapterTarget : Prop :=
  ∀ T : LevelTree,
    ∃ F : SupportedFamily Parameters Parameters, IsParameterAdapter T F ∧
      ∃ R : SupportedFamily (BoundarySphere (rootN T)) (BoundarySphere (rootN T)),
        IsRootAdapter T R ∧
        ∀ (d : ℕ) (a : Parameters), R.G d (rootCoface T a) = rootCoface T (F.G d a)

end Poincare4D.IdealAdapter
