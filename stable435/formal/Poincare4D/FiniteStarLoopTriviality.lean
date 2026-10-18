import Poincare4D.OpenCoverLoopTriviality

/-! Finite star-shaped actual open covers have no extra loop-map generators.
The leaf sets are disjoint and each overlap with the central set is path
connected. The proof repeatedly uses the genuine two-set Van Kampen pushout. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AdjunctionGroupGeneration
open Set Topology ContinuousMap
universe u v
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem killsPi1_fin_star (f : C(X,Y)) :
    ∀ (n : ℕ) (U : Set X) (V : Fin n → Set X),
      IsOpen U → (∀ k,IsOpen (V k)) → Pairwise (fun k l => Disjoint (V k) (V l)) →
      PathConnectedSpace U → (∀ k,PathConnectedSpace (V k)) →
      (∀ k,PathConnectedSpace (U ∩ V k : Set X)) →
      KillsPi1 (f.comp (subsetInclusion U)) →
      (∀ k,KillsPi1 (f.comp (subsetInclusion (V k)))) →
      PathConnectedSpace (U ∪ ⋃ k,V k : Set X) ∧
        KillsPi1 (f.comp (subsetInclusion (U ∪ ⋃ k,V k))) := by
  intro n
  induction n with
  | zero =>
    intro U V _ _ _ hpc _ _ hfU _
    rw [Set.iUnion_of_empty V,union_empty]
    exact ⟨hpc,hfU⟩
  | succ n ih =>
    intro U V hU hV hd hpcU hpcV hpcInt hfU hfV
    let W : Fin n → Set X := fun k => V k.castSucc
    let A := U ∪ ⋃ k,W k
    let B := V (Fin.last n)
    obtain ⟨hpcA,hfA⟩ := ih U W hU (fun k => hV k.castSucc)
      (fun i j hij => hd fun he => hij (Fin.castSucc_inj.mp he)) hpcU
      (fun k => hpcV k.castSucc) (fun k => hpcInt k.castSucc) hfU (fun k => hfV k.castSucc)
    have hinter : A ∩ B = U ∩ B := by
      ext x
      constructor
      · rintro ⟨hx,hb⟩
        rcases hx with hx | hx
        · exact ⟨hx,hb⟩
        · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
          have hne : i.castSucc ≠ Fin.last n := by
            intro he
            have hh := congrArg Fin.val he
            simp only [Fin.val_castSucc,Fin.val_last] at hh
            omega
          exact (disjoint_left.mp (hd hne) hi hb).elim
      · rintro ⟨hu,hb⟩
        exact ⟨Or.inl hu,hb⟩
    let : PathConnectedSpace A := hpcA
    let : PathConnectedSpace B := hpcV (Fin.last n)
    let : PathConnectedSpace (A ∩ B : Set X) := by rw [hinter]; exact hpcInt (Fin.last n)
    have hAo : IsOpen A := hU.union (isOpen_iUnion fun k => hV k.castSucc)
    let z : (A ∩ B : Set X) := Classical.choice inferInstance
    have hpcAB := pathConnectedSpace_union A B ⟨z,z.2⟩
    have hfAB := killsPi1_union A B hAo (hV (Fin.last n)) f hfA (hfV (Fin.last n))
    rw [iUnion_fin_add_one_eq_iUnion_castSucc V,← union_assoc]
    exact ⟨hpcAB,hfAB⟩

/-- A real finite open-star cover detects triviality of the entire map on
fundamental groups; no generation or retract claim is assumed. -/
theorem killsPi1_of_finite_star {ι : Type v} [Finite ι]
    (U : Set X) (V : ι → Set X) (hU : IsOpen U) (hV : ∀ k,IsOpen (V k))
    (hcover : U ∪ ⋃ k,V k = univ) (hd : Pairwise fun k l => Disjoint (V k) (V l))
    [PathConnectedSpace U] [∀ k,PathConnectedSpace (V k)] [∀ k,PathConnectedSpace (U ∩ V k : Set X)]
    (f : C(X,Y)) (hfU : KillsPi1 (f.comp (subsetInclusion U)))
    (hfV : ∀ k,KillsPi1 (f.comp (subsetInclusion (V k)))) : KillsPi1 f := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let W := fun k => V (e.symm k)
  have he : (⋃ k,W k) = ⋃ k,V k := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨k,hk⟩ => ⟨e.symm k,hk⟩,fun ⟨k,hk⟩ => ⟨e k,by simpa [W] using hk⟩⟩
  obtain ⟨_,hf⟩ := killsPi1_fin_star f (Fintype.card ι) U W hU (fun k => hV _)
    (fun i j hij => hd fun h => hij (e.symm.injective h)) inferInstance
    (fun k => inferInstanceAs (PathConnectedSpace (V (e.symm k))))
    (fun k => inferInstanceAs (PathConnectedSpace (U ∩ V (e.symm k) : Set X))) hfU (fun k => hfV _)
  rw [he,hcover] at hf
  exact hf.precomp ⟨fun x => ⟨x,mem_univ x⟩,continuous_id.subtype_mk _⟩

end Poincare4D.AdjunctionGroupGeneration
