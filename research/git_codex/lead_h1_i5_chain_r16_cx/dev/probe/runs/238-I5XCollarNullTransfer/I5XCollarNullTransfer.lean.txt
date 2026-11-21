import I5XCollarFreeHomotopy
import I5XCollarInteriorPush

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

abbrev ambientCollarLoop {X : Set (W U)} (f : C(CollarCircle, frontier X)) :
    Path (f (collarTurn 0)).val (f (collarTurn 0)).val :=
  (readCollarLoop f).map continuous_subtype_val

/-- The original contraction can follow a change of marking through the same
band. Its interior replacement fixes the resulting based boundary loop. -/
theorem collar_null_after_free_track {X B : Set (W U)} (hB : IsOpen B)
    {f g : C(CollarCircle, frontier X)} (H : f.Homotopy g)
    (hH : ∀ z, (H z).val ∈ B)
    (F : (ambientCollarLoop f).Homotopy (Path.refl (f (collarTurn 0)).val))
    (hF : ∀ z, F z ∈ B) (hg : ∀ q, (g q).val ∈ interiorStratum U) :
    ∃ F' : (ambientCollarLoop g).Homotopy (Path.refl (g (collarTurn 0)).val),
      ∀ z, F' z ∈ B ∩ interiorStratum U := by
  have hfB (q : CollarCircle) : (f q).val ∈ B := by simpa only [H.apply_zero] using hH (0,q)
  have hgB (q : CollarCircle) : (g q).val ∈ B := by simpa only [H.apply_one] using hH (1,q)
  let fb : C(CollarCircle,B) :=
    ⟨fun q => ⟨(f q).val,hfB q⟩, (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  let gb : C(CollarCircle,B) :=
    ⟨fun q => ⟨(g q).val,hgB q⟩, (continuous_subtype_val.comp g.continuous).subtype_mk _⟩
  let Hb : fb.Homotopy gb := {
    toFun := fun z => ⟨(H z).val,hH z⟩
    continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
    map_zero_left := fun q => Subtype.ext (congrArg (fun w : frontier X => w.val) (H.apply_zero q))
    map_one_left := fun q => Subtype.ext (congrArg (fun w : frontier X => w.val) (H.apply_one q)) }
  let Fb : (readCollarLoop fb).Homotopy (Path.refl (fb (collarTurn 0))) := {
    toFun := fun z => ⟨F z,hF z⟩
    continuous_toFun := F.continuous.subtype_mk _
    map_zero_left := fun t => Subtype.ext (F.apply_zero t)
    map_one_left := fun t => Subtype.ext (F.apply_one t)
    prop' := by
      intro t u hu
      apply Subtype.ext
      rcases (show u = 0 ∨ u = 1 from hu) with rfl | rfl
      · exact (F.source t).trans (ambientCollarLoop f).source.symm
      · exact (F.target t).trans (ambientCollarLoop f).target.symm }
  obtain ⟨G,_⟩ := free_circle_homotopy_of_based Fb fb (fun _ => rfl)
  obtain ⟨J⟩ := readCollarLoop_null_of_free_homotopy (Hb.symm.trans G)
  let V : C(B, W U) := ⟨Subtype.val,continuous_subtype_val⟩
  let J' : (ambientCollarLoop g).Homotopy (Path.refl (g (collarTurn 0)).val) := by
    exact J.map V
  exact exists_interior_nullhomotopy hB (ambientCollarLoop g) (fun t => hg (collarTurn t))
    J' (fun z => (J z).property)

/-- Normalize the whole input family. Count is preserved and homotopies
stay within the original band, including when the old loops used the faces. -/
theorem prepare_collar_circle_input {X B : Set (W U)} (N : NeatFrontier U X)
    (hB : IsOpen B) {k : ℕ} (base : Fin k → frontier X)
    (loop : ∀ i, Path (base i) (base i))
    (hgen : I5C.GeneratesPi1Normal base loop)
    (hnull : ∀ i, ∃ F : ((loop i).map continuous_subtype_val).Homotopy
      (Path.refl (base i).val), ∀ z, F z ∈ B) :
    ∃ f : Fin k → C(CollarCircle,frontier X),
      I5C.GeneratesPi1Normal (fun i => f i (collarTurn 0)) (fun i => readCollarLoop (f i)) ∧
      (∀ i q, (f i q).val ∈ B ∩ interiorStratum U) ∧
      ∀ i, ∃ F : (ambientCollarLoop (f i)).Homotopy (Path.refl (f i (collarTurn 0)).val),
        ∀ z, F z ∈ B ∩ interiorStratum U := by
  choose f hf using fun i => path_factors_through_collarTurn (loop i)
  have hbase : (fun i => f i (collarTurn 0)) = base := funext fun i =>
    (hf i 0).trans (loop i).source
  subst base
  have hloop : (fun i => readCollarLoop (f i)) = loop := by
    funext i
    apply Path.ext
    exact funext (hf i)
  subst loop
  choose F hF using hnull
  have hfB (i : Fin k) (q : CollarCircle) : (f i q).val ∈ B := by
    obtain ⟨t,rfl⟩ := collarTurn_surjective q
    have hm := hF i (0,t)
    rw [(F i).apply_zero] at hm
    exact hm
  choose g H hH hg using fun i => frontier_push_compact_in_band N hB (f i) (hfB i)
  refine ⟨g,collar_normal_generators_of_free_homotopy _ _ H hgen,?_,?_⟩
  · intro i q
    refine ⟨?_,hg i q⟩
    simpa only [(H i).apply_one] using hH i (1,q)
  · intro i
    exact collar_null_after_free_track hB (H i) (hH i) (F i) (hF i) (hg i)

end Poincare4D.H1.Handle.I5X
