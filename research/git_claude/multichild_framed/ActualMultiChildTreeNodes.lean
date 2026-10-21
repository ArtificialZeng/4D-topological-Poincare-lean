import ActualMultiChildGluing
import Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions

/-!
# CL-ACTUAL-MULTICHILD-FRAMED, MC3: the comparison at every node of an arbitrary signed level tree

Root dispatch `7ae03052c`. CP2 (`f74f3193d`) proves the comparison for the original caps `cap sign k 0`. The actual
tree, `ArbitraryTree.nodeEmbedding`, places each child through `cap sign k q`, where `q` is the child's OWN kink count.
This file shows that CP2 already covers those caps, and so applies at every node of every `LevelTree`:

* `baseRescale_cofaceParam`: the explicit base-radius change (`baseRescale`, the only place where the child kink
  count enters `cap`) sends the coattaching face of `CompactHandle q` to that of `CompactHandle 0`, parameter by
  parameter;
* **`cap_cofaceParam`**: the actual coface of a child with ANY kink count `q` is the CP0 source,
  `cap sign k q (cofaceParam q a) = multiCoface sign k a`;
* `multiChildFramed_counts`: the SAME glued `H` of CP2 sends the actual cofaces of children with arbitrary kink counts
  `count k` to their targets;
* `nodeEmbedding_child_coface`: in the root handle, the coface of the child at kink `k` of `v` is the parent node's
  image of `multiCoface (T.sign d v) k a`;
* **`node_multiChildFramed`**: at every vertex `v` of every depth `d` of an arbitrary signed finitely branching
  `LevelTree`, there is one parent-fixing homeomorphism of `v`'s boundary sphere. It sends the actual cofaces of ALL
  actual tree children of `v` to their targets simultaneously. It is conditional on Codex's window product at the
  signs of `v`.

Not claimed: compatible choices of these per-node maps through depth, the τ-labelled six-stage control, radial
coherence, Thm 5.1 control, `FullProductExists`, Casson standardness, DET, Poincaré.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualMultiChildFramed

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.CassonDesignRealization.ArbitraryFinite
open Poincare4D.CoreFramedTubeBridge
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex childCount)

variable {n : ℕ}

/-- The base-radius change sends the coattaching face of a `q`-kink handle to that of the zero-kink handle. -/
theorem baseRescale_cofaceParam (q : ℕ) (a : Parameters) :
    CassonMarkedFamily.Arbitrary.baseRescale q (cofaceParam q a) = cofaceParam 0 a := by
  apply Prod.ext
  · apply Subtype.ext
    change (FiniteKinkPorts.outerRadius 0 / FiniteKinkPorts.outerRadius q) •
        ((FiniteKinkPorts.outerRadius q / 2) • (a.2 : ℂ)) = (FiniteKinkPorts.outerRadius 0 / 2) • (a.2 : ℂ)
    rw [smul_smul]
    congr 1
    field_simp [(FiniteKinkPorts.outerRadius_pos q).ne']
  · rfl

/-- **The actual coface of a child does not depend on the child's own kink count.** -/
theorem cap_cofaceParam (sign : Fin n → Bool) (k : Fin n) (q : ℕ) (a : Parameters) :
    CassonDesignRealization.ArbitraryTree.cap sign k q (cofaceParam q a) = multiCoface sign k a := by
  have h : CassonDesignRealization.ArbitraryTree.capCoordinates q (cofaceParam q a) =
      CassonDesignRealization.ArbitraryTree.capCoordinates 0 (cofaceParam 0 a) := by
    change (zeroParentCoordinates Fin.elim0).symm (CassonMarkedFamily.Arbitrary.baseRescale q (cofaceParam q a)) =
      (zeroParentCoordinates Fin.elim0).symm (CassonMarkedFamily.Arbitrary.baseRescale 0 (cofaceParam 0 a))
    rw [baseRescale_cofaceParam, baseRescale_cofaceParam]
  change finitePair sign (childrenInclusion sign (fun _ => 0)
      (fun _ => Fin.elim0) ⟨k, CassonDesignRealization.ArbitraryTree.capCoordinates q (cofaceParam q a)⟩) =
    finitePair sign (childrenInclusion sign (fun _ => 0)
      (fun _ => Fin.elim0) ⟨k, CassonDesignRealization.ArbitraryTree.capCoordinates 0 (cofaceParam 0 a)⟩)
  rw [h]

/-- **The comparison for arbitrary child kink counts**: the actual cofaces `cap sign k (count k)` of children with
their own kink counts. -/
theorem multiChildFramed_counts (sign : Fin n → Bool) (count : Fin n → ℕ)
    (hΦ : ∀ k, ActualBoundaryPsi.TargetWindowProduct.FullProductExists (sign k)) :
    ∃ H : BoundarySphere n ≃ₜ BoundarySphere n,
      (∀ p : FiniteKinkPorts.OuterTorus n, H (parentOuterN p) = parentOuterN p) ∧
      ∀ (k : Fin n) (a : Parameters),
        ∃ ha : CassonDesignRealization.ArbitraryTree.cap sign k (count k) (cofaceParam (count k) a) ∈ boundarySet n,
          (H ⟨_, ha⟩).val = multiTarget sign (fun _ => true) sign k a := by
  obtain ⟨H, hP, hC⟩ := multiChildFramed_of_product sign hΦ
  refine ⟨H, hP, fun k a => ?_⟩
  obtain ⟨ha, hH⟩ := hC k a
  have he := cap_cofaceParam sign k (count k) a
  have ha' : CassonDesignRealization.ArbitraryTree.cap sign k (count k) (cofaceParam (count k) a) ∈ boundarySet n := by
    rw [he]
    exact ha
  refine ⟨ha', ?_⟩
  have hpt : (⟨_, ha'⟩ : BoundarySphere n) = ⟨multiCoface sign k a, ha⟩ := Subtype.ext he
  rw [hpt]
  exact hH

/-! ### Every node of a level tree -/

/-- The actual coface of the tree child at kink `k` of `v`, in `v`'s handle coordinates, through the actual tree cap
(with the child's own kink count). -/
def treeCoface (T : LevelTree) (d : ℕ) (v : Vertex T d) (k : Fin (T.kinkCount d v)) (a : Parameters) :
    CompactHandle (T.kinkCount d v) :=
  CassonDesignRealization.ArbitraryTree.cap (T.sign d v) k (childCount T d ⟨v, k⟩)
    (cofaceParam (childCount T d ⟨v, k⟩) a)

theorem treeCoface_eq (T : LevelTree) (d : ℕ) (v : Vertex T d) (k : Fin (T.kinkCount d v)) (a : Parameters) :
    treeCoface T d v k a = multiCoface (T.sign d v) k a :=
  cap_cofaceParam _ _ _ _

/-- **The actual tree places the coface of the child at kink `k` of `v` as `v`'s image of the CP0 source.** -/
theorem nodeEmbedding_child_coface (T : LevelTree) (d : ℕ) (v : Vertex T d) (k : Fin (T.kinkCount d v))
    (a : Parameters) :
    CassonDesignRealization.ArbitraryTree.nodeEmbedding T (d + 1) ((T.children d).symm ⟨v, k⟩)
        (cofaceParam (T.kinkCount (d + 1) ((T.children d).symm ⟨v, k⟩)) a) =
      CassonDesignRealization.ArbitraryTree.nodeEmbedding T d v (treeCoface T d v k a) := by
  rw [treeCoface_eq]
  change CassonDesignRealization.ArbitraryTree.nodeEmbedding T d (T.children d ((T.children d).symm ⟨v, k⟩)).1
      (CassonDesignRealization.ArbitraryTree.cap (T.sign d (T.children d ((T.children d).symm ⟨v, k⟩)).1)
        (T.children d ((T.children d).symm ⟨v, k⟩)).2 (T.kinkCount (d + 1) ((T.children d).symm ⟨v, k⟩))
        (cofaceParam (T.kinkCount (d + 1) ((T.children d).symm ⟨v, k⟩)) a)) = _
  rw [cap_cofaceParam]
  have hc : T.children d ((T.children d).symm ⟨v, k⟩) = ⟨v, k⟩ := Equiv.apply_symm_apply _ _
  generalize T.children d ((T.children d).symm ⟨v, k⟩) = c at hc ⊢
  subst hc
  rfl

/-- **The simultaneous framed comparison at every node of an arbitrary signed level tree**, conditional on Codex's
window product at the signs of that node. -/
theorem node_multiChildFramed (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (hΦ : ∀ k, ActualBoundaryPsi.TargetWindowProduct.FullProductExists (T.sign d v k)) :
    ∃ H : BoundarySphere (T.kinkCount d v) ≃ₜ BoundarySphere (T.kinkCount d v),
      (∀ p : FiniteKinkPorts.OuterTorus (T.kinkCount d v), H (parentOuterN p) = parentOuterN p) ∧
      ∀ (k : Fin (T.kinkCount d v)) (a : Parameters), ∃ ha : treeCoface T d v k a ∈ boundarySet _,
        (H ⟨treeCoface T d v k a, ha⟩).val = multiTarget (T.sign d v) (fun _ => true) (T.sign d v) k a :=
  multiChildFramed_counts (T.sign d v) (fun k => childCount T d ⟨v, k⟩) hΦ

/-- The same at every node of every level tree, from the window product at both signs. -/
theorem tree_multiChildFramed (hΦ : ∀ s : Bool, ActualBoundaryPsi.TargetWindowProduct.FullProductExists s)
    (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    ∃ H : BoundarySphere (T.kinkCount d v) ≃ₜ BoundarySphere (T.kinkCount d v),
      (∀ p : FiniteKinkPorts.OuterTorus (T.kinkCount d v), H (parentOuterN p) = parentOuterN p) ∧
      ∀ (k : Fin (T.kinkCount d v)) (a : Parameters), ∃ ha : treeCoface T d v k a ∈ boundarySet _,
        (H ⟨treeCoface T d v k a, ha⟩).val = multiTarget (T.sign d v) (fun _ => true) (T.sign d v) k a :=
  node_multiChildFramed T d v (fun _ => hΦ _)

end Poincare4D.ActualMultiChildFramed
