import DepthTubes

/-!
# CL-ACTUAL-DEPTH-DESIGN, CP2: the finite simultaneous supported pasting and the finite-depth family

Root dispatch `8bac9e4f6`, CP2. All inputs are actual and unconditional: MC4's node patterns, made unconditional by
Codex's product in CP0, and the tube facts of CP1.

* `nodeP T D w` is the actual node pattern at `w` (`tree_nodePattern_actual`). It FIXES the whole boundary torus
  (`nodeP_boundary`) and carries every actual child pattern onto the standard one (`nodeP_pattern`).
* **The increment** `increment T D` is ONE homeomorphism of `Parameters`. It is pasted simultaneously over all
  standard depth-`D` tubes by the receipt-99 quotient gluing. The pieces are:
  - the closed complement `closure (stdTubes T D)ᶜ`, on which the increment is the identity;
  - one copy of `Parameters` per vertex `w`, on which it is `stdPath w ∘ nodeP w`.

  The seams agree (`compat`) and the values separate (`sep`), because a point of the complement in a tube lies on its
  FRONTIER, and that frontier is in the boundary-torus image (CP1 `frontier_stdTube`). The tubes are disjoint (CP1).
  - `increment_tube`: `increment (stdPath w b) = stdPath w (nodeP w b)`. The increment acts in the coordinates AFTER
    the standard tube.
  - `increment_off`: the increment is the identity off the standard depth-`D` tubes.
* `designMap T D` is defined by `designMap 0 = id` and `designMap (D+1) = increment D ∘ designMap D`.
  **`designMap_design`** proves the corrected contract `DepthDesign T D (designMap T D)` at every finite depth:
  - the outer torus is fixed;
  - every actual tube of depth `≤ D` goes SETWISE onto its standard tube;
  - the exact original marking holds on every tube's boundary torus;
  - the deepest level is pointwise.
* **`depthDesignFamily`**: `DepthDesignFamily T` holds for EVERY signed finitely branching `LevelTree`, together with
  the step formulas `designMap_step_tube` and `designMap_support`.

Not claimed: a limit of `designMap`, infinite convergence, a global infinite homeomorphism, diameter decay,
smoothness, six-stage control, the S-B handle, Casson standardness, DET or Poincaré. Nested Whitehead tori need not
shrink.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDepthDesign

open Set Metric Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualMultiChildFramed
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)

section Pasting

variable (T : LevelTree)

/-! ### The actual node patterns, fixed by choice -/

/-- The actual node pattern at a vertex (MC4, unconditional). -/
noncomputable def nodeP (D : ℕ) (w : Vertex T D) : Parameters ≃ₜ Parameters :=
  Classical.choose (tree_nodePattern_actual T D w)

theorem nodeP_boundary (D : ℕ) (w : Vertex T D) (a : Parameters) (ha : a ∈ boundaryP) : nodeP T D w a = a :=
  (Classical.choose_spec (tree_nodePattern_actual T D w)).1 a ha

theorem nodeP_pattern (D : ℕ) (w : Vertex T D) (k : Fin (T.kinkCount D w)) (a : Parameters) :
    nodeP T D w (patternAct (T.sign D w) k a) = stdPattern (T.sign D w) k a :=
  (Classical.choose_spec (tree_nodePattern_actual T D w)).2 k a

theorem nodeP_symm_boundary (D : ℕ) (w : Vertex T D) (a : Parameters) (ha : a ∈ boundaryP) :
    (nodeP T D w).symm a = a :=
  (Homeomorph.symm_apply_eq _).2 (nodeP_boundary T D w a ha).symm

/-! ### The pieces -/

/-- The closed complement of the standard depth-`D` tubes. -/
def outerPiece (D : ℕ) : Set Parameters := closure (stdTubes T D)ᶜ

instance compactOuterPiece (D : ℕ) : CompactSpace (outerPiece T D) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- The pieces: the closed complement, and one copy of the parameters per standard depth-`D` tube. -/
abbrev Pieces (D : ℕ) := outerPiece T D ⊕ (Σ _ : Vertex T D, Parameters)

/-- The position of a piece point. -/
def posE (D : ℕ) : Pieces T D → Parameters :=
  Sum.elim (fun x => (x : Parameters)) (fun x => stdPath T D x.1 x.2)

/-- The new value: the identity off the tubes, the node pattern in the coordinates after each standard tube. -/
def valV (D : ℕ) : Pieces T D → Parameters :=
  Sum.elim (fun x => (x : Parameters)) (fun x => stdPath T D x.1 (nodeP T D x.1 x.2))

theorem continuous_posE (D : ℕ) : Continuous (posE T D) :=
  continuous_sumElim.2 ⟨continuous_subtype_val, continuous_sigma fun w => continuous_stdPath T D w⟩

theorem continuous_valV (D : ℕ) : Continuous (valV T D) :=
  continuous_sumElim.2 ⟨continuous_subtype_val,
    continuous_sigma fun w => (continuous_stdPath T D w).comp (nodeP T D w).continuous⟩

/-- A point of the closed complement inside a standard tube lies on the tube's boundary-torus image. -/
theorem outer_tube_boundary (D : ℕ) (x : Parameters) (hx : x ∈ outerPiece T D) (w : Vertex T D)
    (hw : x ∈ range (stdPath T D w)) : ∃ c ∈ boundaryP, stdPath T D w c = x := by
  have hfr : x ∈ frontier (range (stdPath T D w)) := by
    rw [(isClosed_stdTube T D w).frontier_eq]
    refine ⟨hw, fun hint => ?_⟩
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hx _ isOpen_interior hint
    exact hz2 (mem_iUnion.2 ⟨w, interior_subset hz1⟩)
  obtain ⟨c, hc, hcx⟩ := frontier_stdTube T D w hfr
  exact ⟨c, hc, hcx⟩

theorem surjective_posE (D : ℕ) : Surjective (posE T D) := by
  intro y
  by_cases hy : y ∈ stdTubes T D
  · obtain ⟨w, b, hb⟩ := mem_iUnion.1 hy
    exact ⟨Sum.inr ⟨w, b⟩, hb⟩
  · exact ⟨Sum.inl ⟨y, subset_closure hy⟩, rfl⟩

theorem surjective_valV (D : ℕ) : Surjective (valV T D) := by
  intro y
  by_cases hy : y ∈ stdTubes T D
  · obtain ⟨w, c, hc⟩ := mem_iUnion.1 hy
    refine ⟨Sum.inr ⟨w, (nodeP T D w).symm c⟩, ?_⟩
    change stdPath T D w (nodeP T D w ((nodeP T D w).symm c)) = y
    rw [Homeomorph.apply_symm_apply, hc]
  · exact ⟨Sum.inl ⟨y, subset_closure hy⟩, rfl⟩

/-- **The seams agree.** -/
theorem compat (D : ℕ) : ∀ p p' : Pieces T D, posE T D p = posE T D p' → valV T D p = valV T D p' := by
  have hmix : ∀ (x : outerPiece T D) (w : Vertex T D) (b : Parameters),
      (x : Parameters) = stdPath T D w b → (x : Parameters) = stdPath T D w (nodeP T D w b) := by
    intro x w b h
    obtain ⟨c, hc, hcx⟩ := outer_tube_boundary T D x x.2 w ⟨b, h.symm⟩
    have hbc : b = c := injective_stdPath T D w (h.symm.trans hcx.symm)
    rw [hbc, nodeP_boundary T D w c hc, hcx]
  rintro (x | ⟨w, b⟩) (x' | ⟨w', b'⟩) h
  · exact h
  · exact hmix x w' b' h
  · exact (hmix x' w b h.symm).symm
  · change stdPath T D w b = stdPath T D w' b' at h
    by_cases hw : w = w'
    · subst hw
      have hb : b = b' := injective_stdPath T D w h
      subst hb
      rfl
    · exact absurd h (fun he => disjoint_left.mp (disjoint_stdPath T D hw) ⟨b, rfl⟩ ⟨b', he.symm⟩)

/-- **The values separate.** -/
theorem sep (D : ℕ) : ∀ p p' : Pieces T D, valV T D p = valV T D p' → posE T D p = posE T D p' := by
  have hmix : ∀ (x : outerPiece T D) (w : Vertex T D) (b : Parameters),
      (x : Parameters) = stdPath T D w (nodeP T D w b) → (x : Parameters) = stdPath T D w b := by
    intro x w b h
    obtain ⟨c, hc, hcx⟩ := outer_tube_boundary T D x x.2 w ⟨_, h.symm⟩
    have hbc : nodeP T D w b = c := injective_stdPath T D w (h.symm.trans hcx.symm)
    have hb : b = c := by
      rw [← nodeP_symm_boundary T D w c hc, ← hbc, Homeomorph.symm_apply_apply]
    rw [hb, hcx]
  rintro (x | ⟨w, b⟩) (x' | ⟨w', b'⟩) h
  · exact h
  · exact hmix x w' b' h
  · exact (hmix x' w b h.symm).symm
  · change stdPath T D w (nodeP T D w b) = stdPath T D w' (nodeP T D w' b') at h
    by_cases hw : w = w'
    · subst hw
      have hb : b = b' := (nodeP T D w).injective (injective_stdPath T D w h)
      subst hb
      rfl
    · exact absurd h (fun he => disjoint_left.mp (disjoint_stdPath T D hw) ⟨_, rfl⟩ ⟨_, he.symm⟩)

/-! ### The increment -/

theorem exists_increment (D : ℕ) :
    ∃ Δ : Parameters ≃ₜ Parameters, ∀ p : Pieces T D, Δ (posE T D p) = valV T D p := by
  obtain ⟨χ, hχc, hχ⟩ := ActualBoundaryPsi.exists_glue (continuous_posE T D) (continuous_valV T D)
    (surjective_posE T D) (compat T D)
  have hinj := ActualBoundaryPsi.glue_injective (surjective_posE T D) (sep T D) hχ
  have hsurj : Surjective χ := fun y => by
    obtain ⟨p, hp⟩ := surjective_valV T D y
    exact ⟨posE T D p, (hχ p).trans hp⟩
  exact ⟨hχc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective χ ⟨hinj, hsurj⟩), hχ⟩

/-- **The depth-`D` increment**: one homeomorphism, pasted simultaneously over all standard depth-`D` tubes. -/
noncomputable def increment (D : ℕ) : Parameters ≃ₜ Parameters :=
  Classical.choose (exists_increment T D)

theorem increment_spec (D : ℕ) (p : Pieces T D) : increment T D (posE T D p) = valV T D p :=
  Classical.choose_spec (exists_increment T D) p

/-- The increment acts in the coordinates AFTER the standard tube. -/
theorem increment_tube (D : ℕ) (w : Vertex T D) (b : Parameters) :
    increment T D (stdPath T D w b) = stdPath T D w (nodeP T D w b) :=
  increment_spec T D (Sum.inr ⟨w, b⟩)

/-- The increment is the identity off the standard depth-`D` tubes. -/
theorem increment_off (D : ℕ) (y : Parameters) (hy : y ∉ stdTubes T D) : increment T D y = y :=
  increment_spec T D (Sum.inl ⟨y, subset_closure hy⟩)

theorem stdPath_boundary_param (D : ℕ) (w : Vertex T D) (b : Parameters) (hb : stdPath T D w b ∈ boundaryP) :
    b ∈ boundaryP := by
  cases D with
  | zero => exact hb
  | succ D => exact absurd hb (ne_of_lt (stdPath_succ_interior T D w b))

theorem increment_boundary (D : ℕ) (a : Parameters) (ha : a ∈ boundaryP) : increment T D a = a := by
  by_cases ha' : a ∈ stdTubes T D
  · obtain ⟨w, b, hb⟩ := mem_iUnion.1 ha'
    have hbB : b ∈ boundaryP := stdPath_boundary_param T D w b (hb ▸ ha)
    rw [← hb, increment_tube, nodeP_boundary T D w b hbB]
  · exact increment_off T D a ha'

theorem increment_symm_tube (D : ℕ) (w : Vertex T D) (c : Parameters) :
    (increment T D).symm (stdPath T D w c) = stdPath T D w ((nodeP T D w).symm c) := by
  rw [Homeomorph.symm_apply_eq, increment_tube, Homeomorph.apply_symm_apply]

theorem increment_symm_off (D : ℕ) (y : Parameters) (hy : y ∉ stdTubes T D) : (increment T D).symm y = y := by
  rw [Homeomorph.symm_apply_eq, increment_off T D y hy]

/-- The increment maps every standard tube of depth `≤ D` into itself. -/
theorem increment_mapsTo (D : ℕ) {d : ℕ} (hd : d ≤ D) (u : Vertex T d) {y : Parameters}
    (hy : y ∈ range (stdPath T d u)) : increment T D y ∈ range (stdPath T d u) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  by_cases hy' : y ∈ stdTubes T (d + e)
  · obtain ⟨w, b, rfl⟩ := mem_iUnion.1 hy'
    rw [increment_tube]
    rcases nested_or_disjoint T d e u w with h | h
    · have hsub := stdPath_range_subset_ancestor T d e w
      rw [h] at hsub
      exact hsub ⟨_, rfl⟩
    · exact absurd hy (disjoint_left.mp h ⟨b, rfl⟩)
  · rw [increment_off T _ y hy']
    exact hy

/-- The inverse increment maps every standard tube of depth `≤ D` into itself. -/
theorem increment_symm_mapsTo (D : ℕ) {d : ℕ} (hd : d ≤ D) (u : Vertex T d) {y : Parameters}
    (hy : y ∈ range (stdPath T d u)) : (increment T D).symm y ∈ range (stdPath T d u) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  by_cases hy' : y ∈ stdTubes T (d + e)
  · obtain ⟨w, c, rfl⟩ := mem_iUnion.1 hy'
    rw [increment_symm_tube]
    rcases nested_or_disjoint T d e u w with h | h
    · have hsub := stdPath_range_subset_ancestor T d e w
      rw [h] at hsub
      exact hsub ⟨_, rfl⟩
    · exact absurd hy (disjoint_left.mp h ⟨c, rfl⟩)
  · rw [increment_symm_off T _ y hy']
    exact hy

/-- **The increment preserves every standard tube of depth `≤ D` setwise.** -/
theorem increment_image_tube (D : ℕ) {d : ℕ} (hd : d ≤ D) (u : Vertex T d) :
    increment T D '' range (stdPath T d u) = range (stdPath T d u) := by
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact increment_mapsTo T D hd u hy
  · intro y hy
    exact ⟨(increment T D).symm y, increment_symm_mapsTo T D hd u hy, Homeomorph.apply_symm_apply _ _⟩

/-- **The increment keeps the exact marking of every tube of depth `≤ D` on its boundary torus.** -/
theorem increment_marking (D : ℕ) {d : ℕ} (hd : d ≤ D) (u : Vertex T d) (a : Parameters) (ha : a ∈ boundaryP) :
    increment T D (stdPath T d u a) = stdPath T d u a := by
  rcases Nat.lt_or_ge d D with hlt | hge
  · obtain ⟨e, rfl⟩ : ∃ e, D = d + (e + 1) := ⟨D - d - 1, by omega⟩
    apply increment_off
    intro hmem
    obtain ⟨w, hw⟩ := mem_iUnion.1 hmem
    exact boundary_not_mem_deeper T d e u w a ha hw
  · obtain rfl : d = D := le_antisymm hd hge
    rw [increment_tube, nodeP_boundary T d u a ha]

/-! ### The finite-depth family -/

/-- **The finite-depth design maps**: `designMap 0 = id`, `designMap (D+1) = increment D ∘ designMap D`. -/
noncomputable def designMap (D : ℕ) : Parameters ≃ₜ Parameters :=
  Nat.rec (motive := fun _ => Parameters ≃ₜ Parameters) (Homeomorph.refl Parameters)
    (fun D G => G.trans (increment T D)) D

theorem designMap_zero : designMap T 0 = Homeomorph.refl Parameters := rfl

theorem designMap_succ (D : ℕ) : designMap T (D + 1) = (designMap T D).trans (increment T D) := rfl

/-- **The corrected finite-depth design holds at every finite depth.** -/
theorem designMap_design : ∀ D : ℕ, DepthDesign T D (designMap T D)
  | 0 => depthDesign_zero T
  | D + 1 => by
    have h := designMap_design D
    have hdeep : ∀ (w : Vertex T (D + 1)) (a : Parameters),
        designMap T (D + 1) (actPath T (D + 1) w a) = stdPath T (D + 1) w a := by
      intro w a
      rw [designMap_succ, Homeomorph.trans_apply, actPath_succ, Function.comp_apply, h.deepest, increment_tube,
        nodeP_pattern]
      rfl
    refine ⟨fun a ha => ?_, fun d hd u => ?_, fun d hd u a ha => ?_, hdeep⟩
    · rw [designMap_succ, Homeomorph.trans_apply, h.outer a ha, increment_boundary T D a ha]
    · rcases Nat.lt_or_ge d (D + 1) with hlt | hge
      · have hdD : d ≤ D := Nat.lt_succ_iff.mp hlt
        have hc : ⇑(designMap T (D + 1)) = ⇑(increment T D) ∘ ⇑(designMap T D) := rfl
        rw [hc, image_comp, h.setwise d hdD u, increment_image_tube T D hdD u]
      · obtain rfl : d = D + 1 := le_antisymm hd hge
        rw [← range_comp]
        exact congrArg range (funext (hdeep u))
    · rcases Nat.lt_or_ge d (D + 1) with hlt | hge
      · have hdD : d ≤ D := Nat.lt_succ_iff.mp hlt
        rw [designMap_succ, Homeomorph.trans_apply, h.marking d hdD u a ha, increment_marking T D hdD u a ha]
      · obtain rfl : d = D + 1 := le_antisymm hd hge
        exact hdeep u a

/-- The step on a standard depth-`D` tube is the actual node pattern, in the coordinates after the tube. -/
theorem designMap_step_tube (D : ℕ) (w : Vertex T D) (b : Parameters) :
    designMap T (D + 1) ((designMap T D).symm (stdPath T D w b)) = stdPath T D w (nodeP T D w b) := by
  rw [designMap_succ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply, increment_tube]

/-- The step is the identity off the standard depth-`D` tubes (target-coordinate support). -/
theorem designMap_support (D : ℕ) (y : Parameters) (hy : y ∉ stdTubes T D) :
    designMap T (D + 1) ((designMap T D).symm y) = y := by
  rw [designMap_succ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply, increment_off T D y hy]

end Pasting

/-- **The corrected finite-depth family exists for every signed finitely branching level tree.** -/
theorem depthDesignFamily (T : LevelTree) : DepthDesignFamily T :=
  ⟨designMap T, designMap_zero T, designMap_design T, designMap_support T⟩

/-- **The same, with every retained law explicit**: the actual node patterns `P`, which fix the boundary and are
standardizing; the family `G`; the step formula on standard tubes; and the support. -/
theorem depthDesignFamily_explicit (T : LevelTree) :
    ∃ (G : ℕ → Parameters ≃ₜ Parameters) (P : ∀ D : ℕ, Vertex T D → Parameters ≃ₜ Parameters),
      (∀ (D : ℕ) (w : Vertex T D), (∀ a ∈ boundaryP, P D w a = a) ∧
        ∀ (k : Fin (T.kinkCount D w)) (a : Parameters),
          P D w (patternAct (T.sign D w) k a) = stdPattern (T.sign D w) k a) ∧
      G 0 = Homeomorph.refl Parameters ∧
      (∀ D, DepthDesign T D (G D)) ∧
      (∀ (D : ℕ) (w : Vertex T D) (b : Parameters),
        G (D + 1) ((G D).symm (stdPath T D w b)) = stdPath T D w (P D w b)) ∧
      ∀ (D : ℕ) (y : Parameters), y ∉ stdTubes T D → G (D + 1) ((G D).symm y) = y :=
  ⟨designMap T, nodeP T, fun D w => ⟨nodeP_boundary T D w, nodeP_pattern T D w⟩, designMap_zero T,
    designMap_design T, designMap_step_tube T, designMap_support T⟩

end Poincare4D.ActualDepthDesign
