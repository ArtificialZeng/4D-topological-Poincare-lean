import RestrictionGeometry
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Topology Metric
open Poincare4D.IdealDesign Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel
open DS045CantorGapIntervals
open Poincare4D.BingShrinking.Whitehead (Ambient)

def coreWord (P : List Bool → Set (List Step)) (e : List Bool) : Set ↥coreK := Subtype.val ⁻¹' wordPiece P e

theorem coreWord_saturated {P θ} (M : AlphaCoreModel P θ) (hP : IsPathDesign P) (e : List Bool) :
    (firstMap M) ⁻¹' (firstMap M '' coreWord P e) = coreWord P e := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    exact (Set.ext_iff.1 (wordPiece_saturated hP M.π M.stepOne e) (x : Ambient)).1
      ⟨(y : Ambient),hy,congrArg Subtype.val he⟩
  · exact fun hx => ⟨x,hx,rfl⟩

theorem coreWord_approx {P θ} (M : AlphaCoreModel P θ) (hA : AdmissibleDesign P θ) (e : List Bool) :
    ∀ δ : ℝ, 0 < δ → ∃ h : ↥(coreWord P e) ≃ₜ ↥(firstMap M '' coreWord P e),
      (∀ x : ↥(coreWord P e), dist (firstMap M x) (h x : ↥(M.π '' coreK)) < δ) ∧
      ∀ x : ↥(coreWord P e), ((x : ↥coreK) : Ambient) ∉ stage4 P (e.length+1) → (h x : ↥(M.π '' coreK)) = firstMap M x := by
  classical
  letI : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  obtain ⟨hP,hne,ρ,ε,κ,W,hρ,hF,hsep⟩ := hA
  let I := {w : List Bool | w.length = e.length}
  letI : Finite ↥I := (finite_length_eq e.length).to_subtype
  let T : ↥I → Set ↥coreK := fun w => coreWord P w
  have hc : ∀ i, IsCompact (T i) := fun i =>
    ((wordPiece_compact hP i).isClosed.preimage continuous_subtype_val).isCompact
  have hd : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨p',hp',hy⟩ := mem_iUnion₂.1 hy
    exact Set.disjoint_left.1 (piece4_disjoint hP (i.2.trans j.2.symm) hp hp'
      (Or.inl (fun he => hij (Subtype.ext he)))) hx hy
  have hu : (⋃ i, T i) = Subtype.val ⁻¹' stage4 P e.length := by
    ext x
    simp only [mem_iUnion,T,coreWord,mem_preimage,mem_stage4,wordPiece]
    constructor
    · rintro ⟨i,p,hp,hx⟩; exact ⟨i.1,i.2,p,hp,hx⟩
    · rintro ⟨w,hw,p,hp,hx⟩; exact ⟨⟨w,hw⟩,p,hp,hx⟩
  apply restrict_piece_of_approximants (firstMap M) (firstMap_continuous M) (firstMap_surjective M)
    T hc hd (fun i => coreWord_saturated M hP i) ⟨e,rfl⟩ {x : ↥coreK | (x : Ambient) ∉ stage4 P (e.length+1)}
  intro δ hδ
  obtain ⟨h,he,hfix⟩ := (idealStepTwo_holds P hP hne ρ ε κ W θ hρ hF hsep M.π M.stepOne).1 (e.length+1) δ hδ
  refine ⟨h,he,fun x hx => hfix x ?_,hfix⟩
  intro hh
  apply hx
  rw [hu]
  exact stage4_succ_subset hP _ hh
end Poincare4D.AnnularLayers
