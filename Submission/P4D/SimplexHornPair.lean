import Submission.P4D.Port436
import Submission.P4D.CubeSimplex
import Submission.P4D.CubeParameters

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual cube-front / simplex-horn pair, in every dimension including zero. -/
noncomputable section
set_option autoImplicit false
open Set Topology Function LashofHandleContract

namespace LashofSimplexHornPair

/-- Existing last-coordinate product/cube homeomorphism on the actual parameters. -/
def productCube (m : ℕ) : (Cube m × unitInterval) ≃ₜ Cube (m+1) :=
  LashofCubeAdapter.cubeProductHomeomorph m

/-- Every coordinate-lower facet is accounted for, including the time facet. -/
theorem productCube_mem_lower_iff (m : ℕ) (z : Cube m × unitInterval) :
    productCube m z ∈ lowerFacetUnion m ↔ z ∈ LashofCubicalIncoming.lowerFaces Finset.univ := by
  change (∃ j : Fin (m+1), Fin.append z.1 (fun _ : Fin 1 => z.2) j = 0) ↔
    z.2 = 0 ∨ ∃ j ∈ (Finset.univ : Finset (Fin m)), z.1 j = 0
  constructor
  · rintro ⟨j,hj⟩
    revert hj
    refine Fin.addCases ?_ ?_ j
    · intro k hk
      exact Or.inr ⟨k,Finset.mem_univ _,by simpa only [Fin.append_left] using hk⟩
    · intro k hk
      exact Or.inl (by simpa only [Fin.append_right] using hk)
  · rintro (ht | ⟨j,_hj,hz⟩)
    · exact ⟨Fin.natAdd m (0 : Fin 1),by simpa only [Fin.append_right] using ht⟩
    · exact ⟨Fin.castAdd 1 j,by simpa only [Fin.append_left] using hz⟩

theorem productCube_image_lowerFaces (m : ℕ) :
    productCube m '' LashofCubicalIncoming.lowerFaces Finset.univ = lowerFacetUnion m := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (productCube_mem_lower_iff m z).mpr hz
  · intro hx
    refine ⟨(productCube m).symm x,?_,(productCube m).apply_symm_apply x⟩
    apply (productCube_mem_lower_iff m _).mp
    simpa only [Homeomorph.apply_symm_apply] using hx

/-- Exact whole-front/whole-horn pair homeomorphism, with no expected pair as input. -/
theorem exists_front_to_simplex_horn (m : ℕ) (i : Fin (m+2)) :
    ∃ e : (Cube m × unitInterval) ≃ₜ Simplex m,
      e '' Set.range (front m) = horn m i := by
  obtain ⟨b,hb⟩ := LashofCubicalIncoming.exists_front_to_lower_face_union m Finset.univ
  change b '' Set.range (front m) = LashofCubicalIncoming.lowerFaces Finset.univ at hb
  let e := (b.trans (productCube m)).trans (cubeSimplexHomeomorph m i)
  refine ⟨e,?_⟩
  calc
    e '' Set.range (front m) = cubeSimplexHomeomorph m i ''
        (productCube m '' (b '' Set.range (front m))) := by
      rw [Set.image_image,Set.image_image]
      rfl
    _ = horn m i := by
      rw [hb,productCube_image_lowerFaces,cubeSimplexHomeomorph_image_lower]

/-- The target horn is genuinely nonempty, also in the interval case m=0. -/
theorem horn_nonempty (m : ℕ) (i : Fin (m+2)) : (horn m i).Nonempty :=
  ⟨cubeToSimplex i 0,(cubeToSimplex_mem_horn_iff i 0).mpr ⟨0,rfl⟩⟩

end LashofSimplexHornPair
