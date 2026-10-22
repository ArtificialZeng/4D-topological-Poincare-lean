import InnerChart

/-!
# CL-ACTUAL-TORUS-PRODUCT-NEIGHBORHOOD: π₁-zero transferred and the exposed Lemma 4.2 input

- **`innerPi1Zero_holds`.** Every loop of the interior torus is null in `T₃ − C₁₋₂`. Run the ACTUAL inward
  isotopy `collarHomotopy` backwards, from the interior torus to the exact `childTor`, then apply the
  already proved `torusPi1Zero_holds` of `childTor`. No interiority, nullity or framing premise is added.
- **`torusSurgeryInput_holds`.** The exposed Freedman Lemma 4.2 input, consisting of:
  - the closed product (CP1) and the inward isotopy from `childTor`;
  - the genuinely open product chart (CP2);
  - π₁-zero of the interior torus;
  - π₁-zero of `childTor`.

  Torus surgery and the algebraic dual are NOT constructed here.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.TorusNeighborhood

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (childTor ThreeStageLowSpineComplement)

/-- **π₁-zero of the interior torus, transferred through the actual isotopy.** -/
theorem innerPi1Zero_holds : innerPi1ZeroTarget := by
  intro T hT v j γ
  have hmem : ∀ p : I × (Circle × Circle), collarHomotopy T v j p ∈ ThreeStageMeridian.threeStagePrefix T \
      ThreeStageMeridian.lowSpine T := fun p => collarPoint_mem T v j _
  let inner : C(loopCircle, ThreeStageLowSpineComplement T) :=
    ⟨fun θ => ⟨collarHomotopy T v j (1, γ θ), hmem _⟩,
      ((collarHomotopy T v j).continuous.comp (continuous_const.prodMk γ.continuous)).subtype_mk _⟩
  let A : ContinuousMap.Homotopy inner ((childTor T v j).comp γ) :=
    { toFun := fun p => ⟨collarHomotopy T v j (σ p.1, γ p.2), hmem _⟩
      continuous_toFun := ((collarHomotopy T v j).continuous.comp
        ((continuous_symm.comp continuous_fst).prodMk (γ.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left := fun θ => by
        apply Subtype.ext
        change collarHomotopy T v j (σ 0, γ θ) = collarHomotopy T v j (1, γ θ)
        rw [symm_zero]
      map_one_left := fun θ => by
        apply Subtype.ext
        change collarHomotopy T v j (σ 1, γ θ) = (childTor T v j (γ θ)).val
        rw [symm_one, ← (collar_holds T hT v j).2.2 (γ θ)]
        change collarPoint T v j (γ θ, _) = collarPoint T v j (γ θ, _)
        congr 2
        apply Subtype.ext
        change ((0 : I) : ℝ) • innerCentre = 0
        simp }
  obtain ⟨x, ⟨F⟩⟩ := DistinguishedTorus.torusPi1Zero_holds T hT v j γ
  let H := A.trans F
  refine ⟨⟨fun p => (H p).val, continuous_subtype_val.comp H.continuous⟩, fun p => (H p).2, fun θ => ?_,
    x.val, fun θ => congrArg Subtype.val (H.apply_one θ)⟩
  change (H (0, θ)).val = _
  rw [H.apply_zero]
  change collarHomotopy T v j (1, γ θ) = _
  change collarPoint T v j (γ θ, ⟨((1 : I) : ℝ) • innerCentre, _⟩) = _
  unfold innerTorPoint
  congr 3
  simp

/-- **The exposed Lemma 4.2 torus-surgery input.** -/
theorem torusSurgeryInput_holds : torusSurgeryInputTarget :=
  ⟨innerProduct_holds, innerChart_holds, innerPi1Zero_holds, DistinguishedTorus.torusPi1Zero_holds⟩

end Poincare4D.TorusNeighborhood
