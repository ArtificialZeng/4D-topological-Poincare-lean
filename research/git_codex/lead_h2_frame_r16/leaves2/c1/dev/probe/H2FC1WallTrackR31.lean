import H2FC1BasisSupplyR3
import H1Band

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open H1.Handle (Side sideSet minusSide)
open H1.Handle.H1F (anchoredOriginalRealization)
open Poincare4D.H1 (mem_exhaustion function_continuous level_strictMono)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}

/-- Both actual walls use the homotopy of the anchored realization. The
raw tail control gives the area on which the motion may be turned on. -/
structure ControlledWallR31 (O : AnchoredOutput seed) (n : ℕ) (s : Side) where
  map : C(unitInterval × W U,W U)
  zero : ∀ x, map (0,x) = x
  fixed : ∀ t x, x ∈ sideSet U s → map (t,x) = x
  end_mem : ∀ x, map (1,x) ∈ sideSet U s
  deep : ∀ t x, x ∉ closure (O.ends.raw.tail (n+1))ᶜ → map (t,x) ∈ O.ends.raw.tail n

def actualWallR31 (O : AnchoredOutput seed) (n : ℕ) (s : Side) : ControlledWallR31 O n s := by
  let R := anchoredOriginalRealization seed
  let h := O.ends.raw.control n
  cases s with
  | bottom =>
    refine ⟨R.bottom_deformation.toHomotopy.toContinuousMap,R.bottom_deformation.toHomotopy.map_zero_left,
      fun t x hx => R.bottom_deformation.eq_fst t hx,?_,?_⟩
    · intro x
      change R.bottom_deformation.toHomotopy (1,x) ∈ range (bottom (U : Set P))
      exact ⟨R.bottom_retraction x,(R.bottom_deformation.toHomotopy.map_one_left x).symm⟩
    · intro t x hx
      by_contra hy
      exact (h.1 t x hx) (subset_closure hy)
  | top =>
    refine ⟨R.top_deformation.toHomotopy.toContinuousMap,R.top_deformation.toHomotopy.map_zero_left,
      fun t x hx => R.top_deformation.eq_fst t hx,?_,?_⟩
    · intro x
      change R.top_deformation.toHomotopy (1,x) ∈ range (top (U : Set P))
      exact ⟨R.top_retraction x,(R.top_deformation.toHomotopy.map_one_left x).symm⟩
    · intro t x hx
      by_contra hy
      exact (h.2.1 t x hx) (subset_closure hy)

private def unitTime (t u : unitInterval) : unitInterval :=
  ⟨t.val * u.val, mul_nonneg t.property.1 u.property.1,
    (mul_le_mul_of_nonneg_left u.property.2 t.property.1).trans (by simpa using t.property.2)⟩

private theorem unitTime_continuous : Continuous (fun q : unitInterval × unitInterval => unitTime q.1 q.2) :=
  ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- Localizing the controlled wall motion near infinity fixes the actual
lower relative pair. The end image off that pair has one compact ambient
support, independent of the homology class and of the degree. -/
theorem c1_controlled_wall_return_R31 (O : AnchoredOutput seed) (n : ℕ) :
    ∃ K : Set (W U), IsCompact K ∧
      ∃ f : C(O.ends.raw.tail n,O.ends.raw.tail n),
        f.Homotopic (ContinuousMap.id _) ∧ EqOn f id (tailLower O.ends.raw n) ∧
        ∀ x, f x ∈ (Subtype.val ⁻¹' K) ∪ tailLower O.ends.raw n := by
  let T := O.ends.raw.tail n
  let A := tailLower O.ends.raw n
  let R := anchoredOriginalRealization seed
  let s := minusSide n
  let H := actualWallR31 O n s
  obtain ⟨j,hj⟩ := R.exhaustion.exists_superset_of_isCompact (O.ends.raw.compact_complement (n+1))
  let α := R.inputs.level j
  let β := R.inputs.level (j+1)
  have hb : α < β := (level_strictMono R) (Nat.lt_succ_self j)
  let u : W U → unitInterval := fun x => Set.projIcc 0 1 zero_le_one ((R.function x - α)/(β-α))
  have hu : Continuous u := continuous_projIcc.comp
    (((function_continuous R).sub continuous_const).div_const _)
  have hu0 {x : W U} (hx : R.function x ≤ α) : u x = 0 :=
    projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hb.le))
  have hu1 {x : W U} (hx : β ≤ R.function x) : u x = 1 :=
    projIcc_of_right_le _ ((le_div_iff₀ (sub_pos.mpr hb)).2 (by linarith))
  have deep {x : W U} (hx : α < R.function x) : x ∉ closure (O.ends.raw.tail (n+1))ᶜ :=
    fun ha => (not_le_of_gt hx) ((mem_exhaustion R j x).1 (hj ha))
  let move : C(unitInterval × T,W U) :=
    ⟨fun q => H.map (unitTime q.1 (u q.2.val),q.2.val), H.map.continuous.comp
      ((unitTime_continuous.comp (continuous_fst.prodMk
        (hu.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
          (continuous_subtype_val.comp continuous_snd))⟩
  have inside (q : unitInterval × T) : move q ∈ T := by
    change H.map (unitTime q.1 (u q.2.val),q.2.val) ∈ T
    by_cases h : R.function q.2.val ≤ α
    · rw [hu0 h,show unitTime q.1 0 = 0 from Subtype.ext (mul_zero _),H.zero]
      exact q.2.property
    · exact H.deep _ _ (deep (lt_of_not_ge h))
  let moveT : C(unitInterval × T,T) := ⟨fun q => ⟨move q,inside q⟩,move.continuous.subtype_mk _⟩
  let f : C(T,T) := ⟨fun x => moveT (1,x),moveT.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let K : Set (W U) := H.map '' ((univ : Set unitInterval) ×ˢ R.exhaustion (j+1))
  refine ⟨K,(isCompact_univ.prod (R.exhaustion.isCompact _)).image H.map.continuous,f,?_,?_,?_⟩
  · let F : (ContinuousMap.id T).Homotopy f :=
      { toContinuousMap := moveT
        map_zero_left := by
          intro x
          apply Subtype.ext
          change H.map (unitTime 0 (u x.val),x.val) = x.val
          rw [show unitTime 0 (u x.val) = 0 from Subtype.ext (zero_mul _),H.zero]
        map_one_left := fun _ => rfl }
    exact ⟨F.symm⟩
  · intro x hx
    apply Subtype.ext
    change H.map (unitTime 1 (u x.val),x.val) = x.val
    rw [c1_tailLower_eq_minusBoundary_R3] at hx
    change x.val ∈ frontier T ∪ (T ∩ sideSet U s) at hx
    rcases hx with hx | hx
    · have hn : x.val ∉ O.ends.raw.tail (n+1) :=
        fun hx' => hx.2 (O.ends.raw.nested n hx')
      have hl := (mem_exhaustion R j x.val).1 (hj (subset_closure hn))
      rw [hu0 hl,show unitTime 1 0 = 0 from Subtype.ext (mul_zero _),H.zero]
    · exact H.fixed _ _ hx.2
  · intro x
    by_cases hx : R.function x.val ≤ β
    · exact Or.inl ⟨(unitTime 1 (u x.val),x.val),⟨mem_univ _, (mem_exhaustion R (j+1) x.val).2 hx⟩,rfl⟩
    · right
      rw [c1_tailLower_eq_minusBoundary_R3]
      change H.map (unitTime 1 (u x.val),x.val) ∈ frontier T ∪ (T ∩ sideSet U s)
      rw [hu1 (le_of_not_ge hx),show unitTime 1 1 = 1 from Subtype.ext (one_mul _)]
      exact Or.inr ⟨H.deep _ _ (deep (hb.trans (lt_of_not_ge hx))),H.end_mem x.val⟩

end Poincare4D.H2F
