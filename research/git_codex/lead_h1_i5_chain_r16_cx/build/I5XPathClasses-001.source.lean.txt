import I5XStatements

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I5X

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

local notation "Q" => Path.Homotopic.Quotient
local notation "qmk" => Path.Homotopic.Quotient.mk

private theorem pathClass_map_trans (f : C(A, B)) {a b c : A} (p : Q a b) (q : Q b c) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Quotient.ind
  rename_i p
  induction q using Quotient.ind
  rename_i q
  change qmk ((p.trans q).map f.continuous) =
    qmk ((p.map f.continuous).trans (q.map f.continuous))
  rw [Path.map_trans]

/-- Surjectivity at one endpoint gives surjectivity on classes between fixed
endpoints once a joining path has been supplied. -/
theorem lift_path_of_pi1_surj (f : C(A, B)) {a b : A} (δ : Path a b)
    (hs : Surjective (FundamentalGroup.map f a)) (γ : Path (f a) (f b)) :
    ∃ ζ : Path a b, Path.Homotopic γ (ζ.map f.continuous) := by
  let d : Q (f a) (f b) := (qmk δ).map f
  let c : Q (f a) (f a) := (qmk γ).trans d.symm
  obtain ⟨l, hl⟩ := hs (FundamentalGroup.fromPath c)
  have hL : l.toPath.map f = c := by
    exact congrArg FundamentalGroup.toPath hl
  obtain ⟨ζ, hζ⟩ := Quotient.exists_rep (l.toPath.trans (qmk δ))
  refine ⟨ζ, (Path.Homotopic.Quotient.eq).mp ?_⟩
  rw [Path.Homotopic.Quotient.mk_map, show qmk ζ = _ from hζ, pathClass_map_trans, hL]
  simp [c, d]

/-- Injectivity on loops at the source reflects relative-endpoint path
homotopy between the same two points. -/
theorem reflect_path_homotopy_of_pi1_inj (f : C(A, B)) {a b : A}
    (hi : Injective (FundamentalGroup.map f a)) (p q : Path a b)
    (h : Path.Homotopic (p.map f.continuous) (q.map f.continuous)) : p.Homotopic q := by
  have he : (qmk p).map f = (qmk q).map f := (Path.Homotopic.Quotient.eq).mpr h
  have hloops : FundamentalGroup.fromPath ((qmk p).trans (qmk q).symm) =
      FundamentalGroup.fromPath ((qmk q).trans (qmk q).symm) := by
    apply hi
    change FundamentalGroup.fromPath (((qmk p).trans (qmk q).symm).map f) =
      FundamentalGroup.fromPath (((qmk q).trans (qmk q).symm).map f)
    rw [pathClass_map_trans, pathClass_map_trans, he]
  have hclasses := congrArg (fun g : FundamentalGroup A a => g.toPath.trans (qmk q)) hloops
  change ((qmk p).trans (qmk q).symm).trans (qmk q) =
    ((qmk q).trans (qmk q).symm).trans (qmk q) at hclasses
  apply (Path.Homotopic.Quotient.eq).mp
  simpa using hclasses

end Poincare4D.H1.Handle.I5X
