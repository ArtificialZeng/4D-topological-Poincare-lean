import ActualCountableTower

noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace Poincare4D.LiteralSequentialColimit
open DifferentialGeometry.Topology.Morse

/-- The SOURCE system contains only spaces and actual transitions. It has no
reference to a desired ambient realization or target homeomorphism. -/
structure System where
  space : ℕ→Type
  topology : ∀n, TopologicalSpace (space n)
  next : ∀n, space n→space (n+1)
  continuous_next : ∀n, Continuous (next n)
attribute [instance] System.topology

/-- Only literal one-step transition edges generate the source colimit. -/
inductive Step (S : System) : (Σn,S.space n)→(Σn,S.space n)→Prop where
  | next (n : ℕ) (x : S.space n) : Step S ⟨n,x⟩ ⟨n+1,S.next n x⟩

/-- The actual quotient of the topological disjoint union, with its standard
quotient/final topology. It is not defined to be an ambient target space. -/
abbrev Colimit (S : System) := Quot (Step S)

def inclusion (S : System) (n : ℕ) (x : S.space n) : Colimit S := Quot.mk _ ⟨n,x⟩

theorem continuous_inclusion (S : System) (n : ℕ) : Continuous (inclusion S n) :=
  continuous_quot_mk.comp continuous_sigmaMk

theorem inclusion_next (S : System) (n : ℕ) (x : S.space n) :
    inclusion S n x=inclusion S (n+1) (S.next n x) := Quot.sound (Step.next n x)

/-- Independent source provenance accumulated from the actual stage subsets. -/
def stageTrace (S : System) (T : ∀n, Set (S.space n)) : Set (Colimit S) :=
  {z | ∃n x, x∈T n ∧ inclusion S n x=z}

section Realization
variable {X : Type} [TopologicalSpace X] (S : System) (g : X→ℝ) (r : ℕ→ℝ)
  (H : ∀n, S.space n≃ₜSublevelSpace g (r n))
  (coherence : ∀n x, (H (n+1) (S.next n x)).val=(H n x).val)

def forward : Colimit S→X := Quot.lift (fun z : Σn,S.space n => (H z.1 z.2).val) (by
  intro z w h
  cases h with
  | next n x => exact (coherence n x).symm)

theorem forward_inclusion (n : ℕ) (x : S.space n) :
    forward S g r H coherence (inclusion S n x)=(H n x).val := rfl

theorem continuous_forward : Continuous (forward S g r H coherence) := by
  apply continuous_quot_lift
  exact continuous_sigma (fun n => continuous_subtype_val.comp (H n).continuous)

include coherence in
/-- Common-index comparison follows from the LITERAL one-step relation and
actual previous-stage realization; the quotient relation is never redefined
as the kernel of the desired physical map. -/
theorem inclusion_eq_of_same_point (hr : Monotone r)
    (n m : ℕ) (x : S.space n) (y : S.space m) (hxy : (H n x).val=(H m y).val) :
    inclusion S n x=inclusion S m y := by
  have main (n : ℕ) (x : S.space n) :
      ∀m, n≤m → ∀y : S.space m, (H n x).val=(H m y).val →
        inclusion S n x=inclusion S m y := by
    intro m hnm
    induction m,hnm using Nat.le_induction with
    | base =>
      intro y h
      exact congrArg (inclusion S n) ((H n).injective (Subtype.ext h))
    | succ m hnm ih =>
      intro y h
      let p : SublevelSpace g (r m) := ⟨(H n x).val,(H n x).property.trans (hr hnm)⟩
      let z := (H m).symm p
      have hz : (H m z).val=(H n x).val := congrArg Subtype.val ((H m).apply_symm_apply p)
      have hj : S.next m z=y := by
        apply (H (m+1)).injective
        exact Subtype.ext ((coherence m z).trans (hz.trans h))
      exact (ih z hz.symm).trans ((inclusion_next S m z).trans (congrArg (inclusion S (m+1)) hj))
  by_cases hnm : n≤m
  · exact main n x m hnm y hxy
  · exact (main m y n (le_of_not_ge hnm) x hxy.symm).symm

theorem forward_injective (hr : Monotone r) : Injective (forward S g r H coherence) := by
  intro z w h
  rcases Quot.exists_rep z with ⟨⟨n,x⟩,rfl⟩
  rcases Quot.exists_rep w with ⟨⟨m,y⟩,rfl⟩
  exact inclusion_eq_of_same_point S g r H coherence hr n m x y h

theorem forward_surjective (hcofinal : ∀c : ℝ, ∃n, c<r n) :
    Surjective (forward S g r H coherence) := by
  intro x
  obtain ⟨n,hn⟩ := hcofinal (g x)
  refine ⟨inclusion S n ((H n).symm ⟨x,hn.le⟩),?_⟩
  exact congrArg Subtype.val ((H n).apply_symm_apply ⟨x,hn.le⟩)

/-- The inverse is proved continuous on each genuine open physical piece
{g<r_n}; the open pieces cover by cofinality. The source retains its independently
defined final quotient topology throughout. -/
def realizationHomeomorph (hg : Continuous g) (hr : Monotone r)
    (hcofinal : ∀c : ℝ, ∃n, c<r n) : Colimit S≃ₜX := by
  let E : Colimit S≃X := Equiv.ofBijective (forward S g r H coherence)
    ⟨forward_injective S g r H coherence hr,forward_surjective S g r H coherence hcofinal⟩
  have hlocal (n : ℕ) : Continuous (fun x : {x : X // g x<r n} => E.symm x.val) := by
    have heq : (fun x : {x : X // g x<r n} => E.symm x.val)=
        (fun x => inclusion S n ((H n).symm ⟨x.val,x.property.le⟩)) := by
      funext x
      apply E.injective
      rw [Equiv.apply_symm_apply]
      change x.val=(H n ((H n).symm ⟨x.val,x.property.le⟩)).val
      exact (congrArg Subtype.val ((H n).apply_symm_apply ⟨x.val,x.property.le⟩)).symm
    rw [heq]
    apply (continuous_inclusion S n).comp
    apply (H n).symm.continuous.comp
    exact continuous_subtype_val.subtype_mk _
  have hi : Continuous E.symm := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨n,hn⟩ := hcofinal (g x)
    have hopen : IsOpen {x : X | g x<r n} := isOpen_lt hg continuous_const
    have hc : ContinuousOn E.symm {x : X | g x<r n} :=
      continuousOn_iff_continuous_domRestrict.mpr (hlocal n)
    exact hc.continuousAt (hopen.mem_nhds hn)
  exact { E with
    continuous_toFun := continuous_forward S g r H coherence
    continuous_invFun := hi }

theorem realizationHomeomorph_inclusion (hg : Continuous g) (hr : Monotone r)
    (hcofinal : ∀c : ℝ, ∃n, c<r n) (n : ℕ) (x : S.space n) :
    realizationHomeomorph S g r H coherence hg hr hcofinal (inclusion S n x)=(H n x).val := rfl

theorem realizationHomeomorph_trace_iff (hg : Continuous g) (hr : Monotone r)
    (hcofinal : ∀c : ℝ, ∃n, c<r n) (Q : Set X) (T : ∀n, Set (S.space n))
    (hT : ∀n x, (H n x).val∈Q ↔ x∈T n) (z : Colimit S) :
    realizationHomeomorph S g r H coherence hg hr hcofinal z∈Q ↔ z∈stageTrace S T := by
  constructor
  · intro hz
    rcases Quot.exists_rep z with ⟨⟨n,x⟩,rfl⟩
    change realizationHomeomorph S g r H coherence hg hr hcofinal (inclusion S n x)∈Q at hz
    rw [realizationHomeomorph_inclusion] at hz
    exact ⟨n,x,(hT n x).mp hz,rfl⟩
  · rintro ⟨n,x,hx,rfl⟩
    rw [realizationHomeomorph_inclusion]
    exact (hT n x).mpr hx

end Realization
end Poincare4D.LiteralSequentialColimit
