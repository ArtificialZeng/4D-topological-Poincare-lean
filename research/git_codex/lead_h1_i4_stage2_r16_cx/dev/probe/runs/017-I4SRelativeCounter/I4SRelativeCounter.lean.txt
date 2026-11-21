import I4CAdjudicateCX
import I4CArchCore
import I4CH2ToFrontierH1

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped unitInterval
namespace Poincare4D.H1.Handle.I4S
open Poincare4D Poincare4D.H1 Poincare4D.H1.Handle I4C
open Poincare4D.CircleHomologyWinding.HurewiczCompat
open DifferentialGeometry.Topology

abbrev TestCircle := sphere (0 : Disk 2) 1

def zeroSlice {A : Type*} [TopologicalSpace A] : C(A,A × ℝ) :=
  ⟨fun x => (x,0), continuous_id.prodMk continuous_const⟩

/-- Relative path straightening on the cylinder, with its two endpoints on the
zero slice. The homotopy fixes the endpoints for its entire duration. -/
theorem cylinder_path_to_zeroSlice {A : Type*} [TopologicalSpace A] {x y : A}
    (p : Path (zeroSlice x) (zeroSlice y)) :
    ∃ q : Path x y, p.Homotopic (q.map zeroSlice.continuous) := by
  let q := p.map continuous_fst
  refine ⟨q, ⟨{
    toFun := fun z => ((p z.2).1, (1 - z.1.val) * (p z.2).2)
    continuous_toFun := (continuous_fst.comp (p.continuous.comp continuous_snd)).prodMk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_snd.comp (p.continuous.comp continuous_snd)))
    map_zero_left := fun t => by simp
    map_one_left := fun t => by
      change ((p t).1, (1 - (1 : ℝ)) * (p t).2) = ((p t).1,0)
      simp
    prop' := ?_ }⟩⟩
  intro s t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl
  · change ((p 0).1, (1 - s.val) * (p 0).2) = p 0
    rw [p.source]
    simp [zeroSlice]
  · change ((p 1).1, (1 - s.val) * (p 1).2) = p 1
    rw [p.target]
    simp [zeroSlice]

/-- A relative π₁ straightening may end at a non-null loop on the side.
The circle loop remains non-null after inclusion in the cylinder. -/
theorem circle_cylinder_relative_pi1_and_nonnullloop :
    (∀ (x y : TestCircle) (p : Path (zeroSlice x) (zeroSlice y)),
      ∃ q : Path x y, p.Homotopic (q.map zeroSlice.continuous)) ∧
    ∃ (x : TestCircle) (p : Path (zeroSlice x) (zeroSlice x)),
      ¬ p.Homotopic (Path.refl (zeroSlice x)) := by
  refine ⟨fun _ _ => cylinder_path_to_zeroSlice, ?_⟩
  obtain ⟨c, hc⟩ := exists_nonzero_h1_circle
  let x : TestCircle := archEPlus
  obtain ⟨g, hg⟩ := hurewiczOne_surjective x (Multiplicative.ofAdd c)
  obtain ⟨p, hp⟩ := Quotient.exists_rep g.toPath
  have hpc : integralLoopHomologyClass p = c := by
    have he : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
      congrArg FundamentalGroup.fromPath hp.symm
    have h := congrArg Multiplicative.toAdd hg
    rwa [he,hurewiczOne_apply] at h
  refine ⟨x, p.map zeroSlice.continuous, fun hn => hc ?_⟩
  let f : C(TestCircle × ℝ,TestCircle) := ⟨Prod.fst, continuous_fst⟩
  have h := hn.map f
  have he : (p.map zeroSlice.continuous).map f.continuous = p :=
    Path.ext (funext fun _ => rfl)
  rw [he] at h
  exact hpc.symm.trans ((integralLoopHomologyClass_eq_of_homotopic h).trans
    (integralLoopHomologyClass_refl x))

end Poincare4D.H1.Handle.I4S
