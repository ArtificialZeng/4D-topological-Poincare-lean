import Submission.P4D.Port436
import Submission.P4D.RegularFamilySpatialGluing
import Submission.P4D.WholeAgreementGerms

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Glue actual regular germs on the interiors of increasing carriers.
This uses the existing total-regular open-cover gluing theorem. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap Simplicial
open LashofHandleContract (RegularFamily)
namespace LashofInteriorCarrierRegularGluing

variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace Q]

/-- Actual germ equality is uniform on a neighborhood of the carrier;
in particular it gives literal evaluation equality at every carrier point. -/
theorem eval_eq_on_carrier_of_restriction_germ_eq {D K : Set M} (hDK : D ⊆ K)
    (f : LashofRegularGerms.Representative P M Q D)
    (g : LashofRegularGerms.Representative P M Q K)
    (h : LashofLocalGermRestriction.restrict hDK (LashofRegularGerms.germ g) =
      LashofRegularGerms.germ f) (p : P) (x : M) (hx : x ∈ D) :
    g.family.eval (p,⟨x,g.contains (hDK hx)⟩) = f.family.eval (p,⟨x,f.contains hx⟩) := by
  obtain ⟨W,hDW,hWg,hWf,he⟩ := (LashofRegularGerms.germ_eq_iff _ _).mp h
  exact he p ⟨x,hDW hx⟩

def interiorUnion (D : ℕ → Set M) : TopologicalSpace.Opens M :=
  ⟨⋃ n, interior (D n), isOpen_iUnion (fun _ => isOpen_interior)⟩

private def relativeInterior (D : ℕ → Set M) (n : ℕ) :
    TopologicalSpace.Opens (interiorUnion D) :=
  ⟨Subtype.val ⁻¹' interior (D n),isOpen_interior.preimage continuous_subtype_val⟩

private def onRelativeInterior (D : ℕ → Set M)
    (f : ∀ n, LashofRegularGerms.Representative P M Q (D n)) (n : ℕ) :
    RegularFamily P (relativeInterior D n) Q where
  eval := ⟨fun z => (f n).family.eval
      (z.1,⟨z.2.val.val,(f n).contains (interior_subset z.2.property)⟩),
    (f n).family.eval.continuous.comp (continuous_fst.prodMk
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd).subtype_mk _))⟩
  regular := by
    have hj : IsOpenEmbedding (fun x : relativeInterior D n =>
        (⟨x.val.val,(f n).contains (interior_subset x.property)⟩ : (f n).domain)) :=
      IsOpenEmbedding.of_comp _ (f n).domain.isOpen.isOpenEmbedding_subtypeVal
        ((interiorUnion D).isOpen.isOpenEmbedding_subtypeVal.comp
          (relativeInterior D n).isOpen.isOpenEmbedding_subtypeVal)
    exact (f n).family.regular.comp
      ((Homeomorph.refl P).isOpenEmbedding.prodMap hj).isLocalHomeomorph

/-- Actual stage restriction-germ equalities produce a regular family on the
union of the carrier interiors, retaining every stage on its full interior.
No separate shrinking, support or neighborhood-stationarity premise occurs. -/
theorem exists_regular_family_on_interior_union
    (D : ℕ → Set M) (hD : ∀ n, D n ⊆ D (n+1))
    (f : ∀ n, LashofRegularGerms.Representative P M Q (D n))
    (hstep : ∀ n, LashofLocalGermRestriction.restrict (hD n)
      (LashofRegularGerms.germ (f (n+1))) = LashofRegularGerms.germ (f n)) :
    ∃ F : RegularFamily P (interiorUnion D) Q,
      ∀ (n : ℕ) (p : P) (x : M) (hx : x ∈ interior (D n)),
        F.eval (p,⟨x,mem_iUnion.mpr ⟨n,hx⟩⟩) =
          (f n).family.eval (p,⟨x,(f n).contains (interior_subset hx)⟩) := by
  have hmono : Monotone D := monotone_nat_of_le_succ hD
  have htail : ∀ (i j : ℕ) (hij : i ≤ j) (p : P) (x : M) (hx : x ∈ D i),
      (f j).family.eval (p,⟨x,(f j).contains (hmono hij hx)⟩) =
        (f i).family.eval (p,⟨x,(f i).contains hx⟩) := by
    intro i j hij p x hx
    induction j,hij using Nat.le_induction with
    | base => rfl
    | @succ j hij ih =>
      exact (eval_eq_on_carrier_of_restriction_germ_eq (hD j) (f j) (f (j+1))
        (hstep j) p x (hmono hij hx)).trans ih
  let U := relativeInterior D
  let g := onRelativeInterior D f
  have hcompat : ∀ i j (p : P) (x : interiorUnion D) (hi : x ∈ U i) (hj : x ∈ U j),
      (g i).eval (p,⟨x,hi⟩) = (g j).eval (p,⟨x,hj⟩) := by
    intro i j p x hi hj
    rcases le_total i j with hij | hji
    · exact (htail i j hij p x.val (interior_subset hi)).symm
    · exact htail j i hji p x.val (interior_subset hj)
  have hcover : ∀ x : interiorUnion D, ∃ n, x ∈ U n := by
    intro x
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show x.val ∈ ⋃ n, interior (D n) from x.property)
    exact ⟨n,hn⟩
  refine ⟨LashofSpatialPasting.glue U g hcompat hcover,?_⟩
  intro n p x hx
  exact LashofSpatialPasting.glue_eval U g hcompat hcover n p
    ⟨⟨x,mem_iUnion.mpr ⟨n,hx⟩⟩,hx⟩

#print axioms eval_eq_on_carrier_of_restriction_germ_eq
#print axioms exists_regular_family_on_interior_union
end LashofInteriorCarrierRegularGluing
