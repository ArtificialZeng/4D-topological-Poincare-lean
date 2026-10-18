import SingularWhitneyMove
import Mathlib.Topology.UrysohnsLemma

/-! Extend actual normal data on a neighborhood of the boundary across an
arbitrary continuous disk. The normal fibers may collapse in the interior.
The construction preserves the entire prescribed boundary neighborhood and
proves the full inverse-image equation for the stationary sheet. Thus it
requires no extension of a nonzero normal framing across the disk. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.SingularNormalExtension
open Set Metric Topology Filter

variable {X E M : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M]

/-- The only normal map supplied here is over U. A compact prescribed region K
contains the base of the stationary sheet B. Outside U the disk misses S.
No normal field, frame, or ambient addition over the whole disk is assumed. -/
theorem exists_singular_extension {r : ℝ} (hr : 0 < r)
    {U K B : Set X} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hBK : B ⊆ K) (S : Set M)
    (P : Set (ball (0 : E) r)) (δ : C(X,M))
    (Φ : C(U × ball (0 : E) r,M))
    (hzero : ∀ p : U, Φ (p,⟨0,mem_ball_self hr⟩) = δ p.val)
    (hpre : ∀ p : U, ∀ z, Φ (p,z) ∈ S ↔ p.val ∈ B ∧ z ∈ P)
    (houtside : ∀ p, p ∉ U → δ p ∉ S) :
    ∃ C : Set X, IsCompact C ∧ C ⊆ U ∧
      ∃ F : C(X × ball (0 : E) r,M),
        (∀ p, F (p,⟨0,mem_ball_self hr⟩) = δ p) ∧
        (∀ (p : U) z, p.val ∈ K → F (p.val,z) = Φ (p,z)) ∧
        (∀ p z, p ∉ C → F (p,z) = δ p) ∧
        ∀ p z, F (p,z) ∈ S ↔ p ∈ B ∧ z ∈ P := by
  classical
  obtain ⟨χ,hχone,hχcompact,hχU,hχbounds⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  let shrink (p : X) (z : ball (0 : E) r) : ball (0 : E) r :=
    ⟨χ p • z.val,by
      apply mem_ball_zero_iff.mpr
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχbounds p).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχbounds p).2).trans_lt
        (mem_ball_zero_iff.mp z.property)⟩
  have hshrink : Continuous (fun p : X × ball (0 : E) r => shrink p.1 p.2) :=
    ((χ.continuous.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  let F : X × ball (0 : E) r → M := fun q => if h : q.1 ∈ U
    then Φ (⟨q.1,h⟩,shrink q.1 q.2) else δ q.1
  have hlocal (p : U) (z : ball (0 : E) r) :
      F (p.val,z) = Φ (p,shrink p.val z) := by
    dsimp only [F]
    rw [dite_eq_left p.property]
  have hout (p : X) (z : ball (0 : E) r) (hp : p ∉ tsupport χ) :
      F (p,z) = δ p := by
    have hc : χ p = 0 := image_eq_zero_of_notMem_tsupport hp
    dsimp only [F]
    split_ifs with h
    · have hs : shrink p z = ⟨0,mem_ball_self hr⟩ := by
        apply Subtype.ext
        simp only [shrink,hc,zero_smul]
      rw [hs,hzero]
    · rfl
  have hcont : Continuous F := by
    let j : U × ball (0 : E) r → X × ball (0 : E) r := Prod.map Subtype.val id
    have hj : IsOpenEmbedding j := hU.isOpenEmbedding_subtypeVal.prodMap
      (Homeomorph.refl _).isOpenEmbedding
    have hcomp : Continuous (F ∘ j) := by
      have h := Φ.continuous.comp (continuous_fst.prodMk (hshrink.comp hj.continuous))
      exact h.congr (fun p => (hlocal p.1 p.2).symm)
    apply continuous_iff_continuousAt.mpr
    rintro ⟨p,z⟩
    by_cases hp : p ∈ U
    · exact hj.continuousAt_iff.mp (hcomp.continuousAt (x := (⟨p,hp⟩,z)))
    · have hpC : p ∉ tsupport χ := fun hc => hp (hχU hc)
      apply (δ.continuous.comp continuous_fst).continuousAt.congr_of_eventuallyEq
      filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage continuous_fst).mem_nhds
        (show (p,z) ∈ Prod.fst ⁻¹' (tsupport χ)ᶜ from hpC)] with q hq
      exact hout q.1 q.2 hq
  refine ⟨tsupport χ,hχcompact,hχU,⟨F,hcont⟩,?_,?_,hout,?_⟩
  · intro p
    change F _ = _
    dsimp only [F]
    split_ifs with h
    · have hs : shrink p ⟨0,mem_ball_self hr⟩ = ⟨0,mem_ball_self hr⟩ := by
        apply Subtype.ext
        simp only [shrink,smul_zero]
      rw [hs,hzero]
    · rfl
  · intro p z hp
    change F _ = _
    rw [hlocal]
    have hs : shrink p.val z = z := by
      apply Subtype.ext
      change χ p.val • z.val = z.val
      rw [hχone hp]
      exact one_smul ℝ _
    rw [hs]
  · intro p z
    change F _ ∈ S ↔ _
    by_cases hp : p ∈ U
    · rw [show F (p,z) = Φ (⟨p,hp⟩,shrink p z) from hlocal ⟨p,hp⟩ z,hpre]
      by_cases hb : p ∈ B
      · have hs : shrink p z = z := by
          apply Subtype.ext
          change χ p • z.val = z.val
          rw [hχone (hBK hb)]
          exact one_smul ℝ _
        rw [hs]
      · exact iff_of_false (fun h => hb h.1) (fun h => hb h.1)
    · have he : F (p,z) = δ p := by dsimp only [F]; rw [dite_eq_right hp]
      rw [he]
      exact iff_of_false (houtside p hp) (fun h => hp (hKU (hBK h.1)))

end Poincare4D.CoreReembedding.SingularNormalExtension
