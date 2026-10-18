import Poincare4D.EndNeighborhoods
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! The simultaneous end control at the start of Freedman section 10's
proper h-cobordism proof. This constructs genuine compact exhaustions with
uniform control of both whole homotopies and all three loop families.
No regular Morse frontier or subsequent handle exchange is claimed. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.ProperEndExhaustion
universe u v w
variable {W : Type u} {P : Type v} {Q : Type w}
  [TopologicalSpace W] [TopologicalSpace P] [TopologicalSpace Q]

/-- The five simultaneous tail conditions used before the end improvements.
The homotopy conditions quantify the entire closed time interval. -/
def StepControl (i : C(P,W)) (j : C(Q,W))
    (H J : C(unitInterval × W,W)) (K L : Set W) : Prop :=
  (∀ t x, x ∉ L → H (t,x) ∉ K) ∧
  (∀ t x, x ∉ L → J (t,x) ∉ K) ∧
  (∀ (x : W) (γ : Path x x), (∀ t, γ t ∉ L) →
    ∃ F : γ.Homotopy (.refl x), ∀ t, F t ∉ K) ∧
  (∀ (x : P) (γ : Path x x), (∀ t, i (γ t) ∉ L) →
    ∃ F : γ.Homotopy (.refl x), ∀ t, i (F t) ∉ K) ∧
  (∀ (x : Q) (γ : Path x x), (∀ t, j (γ t) ∉ L) →
    ∃ F : γ.Homotopy (.refl x), ∀ t, j (F t) ∉ K)

private theorem exists_step [WeaklyLocallyCompactSpace W]
    (i : C(P,W)) (j : C(Q,W)) (hi : IsProperMap i) (hj : IsProperMap j)
    (H J : C(unitInterval × W,W)) (hH : IsProperMap H) (hJ : IsProperMap J)
    (hW : SimplyConnectedAtInfinity W) (hP : SimplyConnectedAtInfinity P)
    (hQ : SimplyConnectedAtInfinity Q) (K C : Set W) (hK : IsCompact K)
    (hC : IsCompact C) :
    ∃ L : Set W, IsCompact L ∧ K ⊆ interior L ∧ C ⊆ L ∧ StepControl i j H J K L := by
  obtain ⟨A,hA,_,hloopsA⟩ := hW K hK
  obtain ⟨B,hB,_,hloopsB⟩ := hP (i ⁻¹' K) (hi.isCompact_preimage hK)
  obtain ⟨D,hD,_,hloopsD⟩ := hQ (j ⁻¹' K) (hj.isCompact_preimage hK)
  let T := K ∪ C ∪ A ∪ i '' B ∪ j '' D ∪
    Prod.snd '' (H ⁻¹' K) ∪ Prod.snd '' (J ⁻¹' K)
  have hT : IsCompact T :=
    ((((((hK.union hC).union hA).union (hB.image i.continuous)).union
      (hD.image j.continuous)).union ((hH.isCompact_preimage hK).image continuous_snd)).union
      ((hJ.isCompact_preimage hK).image continuous_snd))
  obtain ⟨L,hL,hTL⟩ := exists_compact_superset hT
  have ht : T ⊆ L := hTL.trans interior_subset
  have hKT : K ⊆ T := by intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
  have hCT : C ⊆ T := by intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
  have hAT : A ⊆ T := by intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  have hBT : i '' B ⊆ T := by intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
  have hDT : j '' D ⊆ T := by intro x hx; exact Or.inl (Or.inl (Or.inr hx))
  refine ⟨L,hL,hKT.trans hTL,hCT.trans ht,?_,?_,?_,?_,?_⟩
  · intro t x hx hmem
    exact hx (ht (Or.inl (Or.inr ⟨(t,x),hmem,rfl⟩)))
  · intro t x hx hmem
    exact hx (ht (Or.inr ⟨(t,x),hmem,rfl⟩))
  · intro x γ hγ
    exact hloopsA x γ (fun t hmem => hγ t (ht (hAT hmem)))
  · intro x γ hγ
    exact hloopsB x γ (fun t hmem => hγ t (ht (hBT ⟨γ t,hmem,rfl⟩)))
  · intro x γ hγ
    exact hloopsD x γ (fun t hmem => hγ t (ht (hDT ⟨γ t,hmem,rfl⟩)))

/-- A single compact exhaustion controls both proper whole homotopies and
contracts loops on the ambient space and both ends at each consecutive step.
The initial exhaustion is arbitrary and is explicitly dominated by the output. -/
theorem exists_controlled_exhaustion [WeaklyLocallyCompactSpace W]
    (i : C(P,W)) (j : C(Q,W)) (hi : IsProperMap i) (hj : IsProperMap j)
    (H J : C(unitInterval × W,W)) (hH : IsProperMap H) (hJ : IsProperMap J)
    (hW : SimplyConnectedAtInfinity W) (hP : SimplyConnectedAtInfinity P)
    (hQ : SimplyConnectedAtInfinity Q) (C : CompactExhaustion W) :
    ∃ E : CompactExhaustion W, (∀ n, C n ⊆ E (n+1)) ∧
      ∀ n, StepControl i j H J (E n) (E (n+1)) := by
  let next (n : ℕ) (K : {s : Set W // IsCompact s}) : {s : Set W // IsCompact s} :=
    ⟨(exists_step i j hi hj H J hH hJ hW hP hQ K.val (C n) K.property
      (C.isCompact n)).choose,
      (exists_step i j hi hj H J hH hJ hW hP hQ K.val (C n) K.property
        (C.isCompact n)).choose_spec.1⟩
  let A : ℕ → {s : Set W // IsCompact s} :=
    fun n => Nat.recOn n ⟨∅,isCompact_empty⟩ next
  have hstep (n : ℕ) : (A n).val ⊆ interior (A (n+1)).val ∧
      C n ⊆ (A (n+1)).val ∧ StepControl i j H J (A n).val (A (n+1)).val :=
    (exists_step i j hi hj H J hH hJ hW hP hQ (A n).val (C n) (A n).property
      (C.isCompact n)).choose_spec.2
  let E : CompactExhaustion W := {
    toFun := fun n => (A n).val
    isCompact' := fun n => (A n).property
    subset_interior_succ' := fun n => (hstep n).1
    iUnion_eq' := iUnion_eq_univ_iff.mpr fun x => by
      obtain ⟨n,hn⟩ := C.exists_mem x
      exact ⟨n+1,(hstep n).2.1 hn⟩ }
  exact ⟨E,fun n => (hstep n).2.1,fun n => (hstep n).2.2⟩

end Poincare4D.ProperEndExhaustion
