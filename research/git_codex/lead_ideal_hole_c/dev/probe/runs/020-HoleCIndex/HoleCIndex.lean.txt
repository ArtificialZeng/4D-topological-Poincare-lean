import HoleCGeometry

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Set

/-- Face, side, model tube and first step of a deeper tube. -/
def holeCLevelIdx (P : List Bool → Set (List Step)) (e : List Bool) (p : List Step) (K : ℕ) :
    Set (Bool × Bool × List Step × Step) :=
  {c | c.2.2.1 ∈ holeCModelIdx P e p c.1 K ∧
    ∃ v : List Step, c.2.2.1 ++ c.2.2.2 :: v ∈ holeCModelIdx P e p c.1 (K + 1)}

theorem finite_holeCLevelIdx {P : List Bool → Set (List Step)} (hP : IsPathDesign P)
    {e : List Bool} {p : List Step} (hp : p ∈ P e) (K : ℕ) :
    (holeCLevelIdx P e p K).Finite := by
  have h : (⋃ d ∈ (univ : Set Bool), ⋃ side ∈ (univ : Set Bool),
      ⋃ r ∈ holeCModelIdx P e p d K,
      (fun st : Step => ((d, side, r, st) : Bool × Bool × List Step × Step)) ''
        ((fun r' : List Step => (r'.drop r.length).headD ⟨1, 0, false⟩) '' holeCModelIdx P e p d (K + 1))).Finite :=
    finite_univ.biUnion fun d _ => finite_univ.biUnion fun side _ =>
      ((isPieceSystem_holeCModel hP hp d).finite K).biUnion fun r _ =>
        (((isPieceSystem_holeCModel hP hp d).finite (K + 1)).image _).image _
  apply h.subset
  rintro ⟨d, side, r, st⟩ ⟨hr, v, hv⟩
  exact mem_biUnion (mem_univ d) (mem_biUnion (mem_univ side)
    (mem_biUnion hr ⟨st, ⟨r ++ st :: v, hv, headD_drop_append r st v _⟩, rfl⟩))

end Poincare4D.IdealDesign
