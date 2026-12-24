import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ArbitraryDiagonalPairs5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SphereCoreControl5D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D
import Mathlib.Basic.Finite.Sigma

set_option maxSynthPendingDepth 3

noncomputable section


/-! The excess pairing of the Step 2 embedded sphere families at a prescribed
positive diagonal, strengthened to injective tagged endpoints, finite incident
fibers on every sphere, and avoidance of the distinguished diagonal
parameters on BOTH sheets. These properties permit simultaneous choices of
Whitney arc strips on the two families of parameter spheres. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

section
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}
  {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
  {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {orient : SmoothOrientation4D M}
  (A : BKKPR20Step2Data5D hU Wctrl orient)

/-- The tagged attaching-sphere preimage is unique given a belt-sphere
crossing point. This uses disjointness of the upper 3-handle tubes. -/
lemma BKKPR20Step2Data5D.att_preimage_unique {i : A.ι} {j j' : A.κ}
    {x y y' : SphereS2}
    (h : (A.belt i).core x = (A.att j).core y)
    (h' : (A.belt i).core x = (A.att j').core y') :
    (j, y) = (j', y') := by
  have hj : j = j' := by
    by_contra hne
    exact Set.disjoint_left.mp (A.R.disjoint_hiTube hne)
      (A.att_core_subset_hiTube j ⟨y, h.symm⟩)
      (A.att_core_subset_hiTube j' ⟨y', h'.symm⟩)
  subst j'
  exact Prod.ext rfl (A.hatt_inj j (h.symm.trans h'))

/-- The analogous uniqueness of the tagged belt-sphere preimage. -/
lemma BKKPR20Step2Data5D.belt_preimage_unique {i i' : A.ι} {j : A.κ}
    {x x' y : SphereS2}
    (h : (A.belt i).core x = (A.att j).core y)
    (h' : (A.belt i').core x' = (A.att j).core y) :
    (i, x) = (i', x') := by
  have hi : i = i' := by
    by_contra hne
    exact Set.disjoint_left.mp (A.R.disjoint_loTube hne)
      (A.belt_core_subset_loTube i ⟨x, h⟩)
      (A.belt_core_subset_loTube i' ⟨x', h'⟩)
  subst i'
  exact Prod.ext rfl (A.hbelt_inj i (h.trans h'.symm))

/-- Given an arbitrary Step 2 distinguished positive diagonal, pair all
remaining crossings with opposite signs, with no repeated tagged crossing
parameters on either family. Each incident fiber of this excess pair index is
finite, as a consequence of the original handle local finiteness and compact
sphere domains. -/
theorem exists_excess_partition_finite_incidence_4d
    (θ_S θ_T : A.ι → SphereS2) (p : A.ι → M)
    (hpS : ∀ i, (A.belt i).core (θ_S i) = p i)
    (hpT : ∀ i, (A.att (A.perm i)).core (θ_T i) = p i)
    (hdiag : ∀ i, manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (A.belt i) (θ_S i))
      (annularSphereLocalCoreMap4D (A.att (A.perm i)) (θ_T i))
      (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) :
    ∃ (χ : Type) (pairX : χ → A.ι) (pairY : χ → A.κ)
      (x y : χ → Bool → SphereS2),
      (∀ k s, (A.belt (pairX k)).core (x k s) = (A.att (pairY k)).core (y k s)) ∧
      (∀ k s, manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A.belt (pairX k)) (x k s))
        (annularSphereLocalCoreMap4D (A.att (pairY k)) (y k s))
        (sphereLocalCoord4D (x k s)) (sphereLocalCoord4D (y k s)) = signToInt s) ∧
      (∀ k s, x k s ≠ θ_S (pairX k)) ∧
      (∀ k s, y k s ≠ θ_T (A.perm.symm (pairY k))) ∧
      (∀ i j (a b : SphereS2), (A.belt i).core a = (A.att j).core b →
        (A.perm i = j → (a, b) ≠ (θ_S i, θ_T i)) →
        ∃ k s, (pairX k, x k s) = (i, a) ∧ (pairY k, y k s) = (j, b)) ∧
      Function.Injective (fun q : χ × Bool => (pairX q.1, x q.1 q.2)) ∧
      Function.Injective (fun q : χ × Bool => (pairY q.1, y q.1 q.2)) ∧
      (∀ i, {k : χ | pairX k = i}.Finite) ∧
      (∀ j, {k : χ | pairY k = j}.Finite) := by
  classical
  let X : A.ι → A.κ → Set (SphereS2 × SphereS2) :=
    fun i j => {q | (A.belt i).core q.1 = (A.att j).core q.2}
  let sig (i : A.ι) (j : A.κ) (q : X i j) : ℤ :=
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (A.belt i) q.1.1)
      (annularSphereLocalCoreMap4D (A.att j) q.1.2)
      (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
  let bsign (i : A.ι) (j : A.κ) (q : X i j) : Bool := decide (0 < sig i j q)
  have hs (i : A.ι) (j : A.κ) (q : X i j) : signToInt (bsign i j q) = sig i j q := by
    rcases manifoldTransverseSign4D_eq_pm_one_s3b orient (A.htrans i j q.1 q.2) with h | h
    · simp only [bsign, sig, h]; decide
    · simp only [bsign, sig, h]; decide
  let Ex (i : A.ι) (j : A.κ) : Set (X i j) :=
    {q | A.perm i = j → q.1 ≠ (θ_S i, θ_T i)}
  letI (i : A.ι) (j : A.κ) : Fintype (X i j) := (A.hfin i j).fintype
  have hEx_fin (i : A.ι) (j : A.κ) : (Ex i j).Finite := Set.toFinite _
  letI (i : A.ι) (j : A.κ) : Fintype (Ex i j) := (hEx_fin i j).fintype
  have hsum_all (i : A.ι) (j : A.κ) :
      (∑ q : X i j, signToInt (bsign i j q)) = if A.perm i = j then 1 else 0 := by
    calc
      _ = ∑ q : X i j, sig i j q := Finset.sum_congr rfl (fun q _ => hs i j q)
      _ = _ := A.hkronecker i j
  have hsum_ex (i : A.ι) (j : A.κ) :
      (∑ q : Ex i j, signToInt (bsign i j q.1)) = 0 := by
    by_cases hij : A.perm i = j
    · subst j
      let p₀ : X i (A.perm i) := ⟨(θ_S i, θ_T i), (hpS i).trans (hpT i).symm⟩
      have hsplit : (∑ q : X i (A.perm i), signToInt (bsign i (A.perm i) q)) =
          signToInt (bsign i (A.perm i) p₀) +
          ∑ q ∈ Finset.univ.erase p₀, signToInt (bsign i (A.perm i) q) :=
        (Finset.add_sum_erase Finset.univ (fun q : X i (A.perm i) => signToInt (bsign i (A.perm i) q))
          (Finset.mem_univ p₀)).symm
      let e : {q : X i (A.perm i) // q ∈ Finset.univ.erase p₀} ≃ Ex i (A.perm i) :=
        { toFun := fun q => ⟨q.1, fun _ he => (Finset.mem_erase.mp q.2).1 (Subtype.ext he)⟩
          invFun := fun q => ⟨q.1, Finset.mem_erase.mpr ⟨fun he => q.2 rfl (congrArg Subtype.val he),
            Finset.mem_univ _⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have heq : (∑ q ∈ Finset.univ.erase p₀, signToInt (bsign i (A.perm i) q)) =
          ∑ q : Ex i (A.perm i), signToInt (bsign i (A.perm i) q.1) := by
        rw [← Finset.sum_attach (Finset.univ.erase p₀)]
        exact Fintype.sum_equiv e (fun q => signToInt (bsign i (A.perm i) q.1))
          (fun q => signToInt (bsign i (A.perm i) q.1)) (fun _ => rfl)
      have hp₀ : signToInt (bsign i (A.perm i) p₀) = 1 :=
        (hs i (A.perm i) p₀).trans (hdiag i)
      have hall := hsum_all i (A.perm i)
      simp only [↓reduceIte] at hall
      rw [hsplit, hp₀, heq] at hall
      linarith
    · let e : Ex i j ≃ X i j :=
        { toFun := Subtype.val
          invFun := fun q => ⟨q, fun h => (hij h).elim⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e (fun q => signToInt (bsign i j q.1))
        (fun q => signToInt (bsign i j q)) (fun _ => rfl), hsum_all, if_neg hij]
  have hEx_bal (i : A.ι) (j : A.κ) : IsAlgebraicallyBalanced (Ex i j) (sig i j) := by
    obtain ⟨inv, hinv, _, hopp⟩ :=
      exists_signReversing_involution_of_sum_zero (S := Ex i j) (fun q => bsign i j q.1) (hsum_ex i j)
    refine IsAlgebraicallyBalanced.of_opposite_involution (hEx_fin i j) ?_ inv hinv ?_
    · intro q hq
      rw [← hs i j q]; cases bsign i j q <;> simp [signToInt]
    · intro q
      rw [← hs i j (inv q).1, ← hs i j q.1, hopp q]
      cases bsign i j q.1 <;> simp [signToInt]
  let Pos (i : A.ι) (j : A.κ) := {q : X i j // q ∈ Ex i j ∧ sig i j q = 1}
  let Neg (i : A.ι) (j : A.κ) := {q : X i j // q ∈ Ex i j ∧ sig i j q = -1}
  let e (i : A.ι) (j : A.κ) : Pos i j ≃ Neg i j := (hEx_bal i j).2.2.some
  let χ := Σ i : A.ι, Σ j : A.κ, Pos i j
  let pt (k : χ) (s : Bool) : X k.1 k.2.1 :=
    if s then k.2.2.1 else (e k.1 k.2.1 k.2.2).1
  have hpt (k : χ) (s : Bool) : pt k s ∈ Ex k.1 k.2.1 := by
    cases s
    · simpa [pt] using (e k.1 k.2.1 k.2.2).2.1
    · simpa [pt] using k.2.2.2.1
  have hsign (k : χ) (s : Bool) : sig k.1 k.2.1 (pt k s) = signToInt s := by
    cases s
    · simpa [pt, signToInt] using (e k.1 k.2.1 k.2.2).2.2
    · simpa [pt, signToInt] using k.2.2.2.2
  have hhit (k : χ) (s : Bool) :
      (A.belt k.1).core (pt k s).1.1 = (A.att k.2.1).core (pt k s).1.2 :=
    (pt k s).2
  have hx_diag (k : χ) (s : Bool) : (pt k s).1.1 ≠ θ_S k.1 := by
    intro h
    have h' : (A.belt k.1).core (pt k s).1.1 = (A.att (A.perm k.1)).core (θ_T k.1) :=
      h ▸ (hpS k.1).trans (hpT k.1).symm
    have he := A.att_preimage_unique (hhit k s) h'
    exact (hpt k s) (congrArg Prod.fst he).symm
      (Prod.ext h (congrArg (fun v : A.κ × SphereS2 => v.2) he))
  have hy_diag (k : χ) (s : Bool) : (pt k s).1.2 ≠ θ_T (A.perm.symm k.2.1) := by
    intro h
    have h' : (A.belt (A.perm.symm k.2.1)).core (θ_S (A.perm.symm k.2.1)) =
        (A.att k.2.1).core (pt k s).1.2 := by
      rw [h]
      have hh := (hpS (A.perm.symm k.2.1)).trans (hpT (A.perm.symm k.2.1)).symm
      rw [A.perm.apply_symm_apply] at hh
      exact hh
    have he := A.belt_preimage_unique (hhit k s) h'
    have hi : k.1 = A.perm.symm k.2.1 := congrArg Prod.fst he
    have hij : A.perm k.1 = k.2.1 := (congrArg A.perm hi).trans (A.perm.apply_symm_apply _)
    exact (hpt k s) hij (Prod.ext
      ((congrArg (fun v : A.ι × SphereS2 => v.2) he).trans (congrArg θ_S hi).symm)
      (h.trans (congrArg θ_T hi).symm))
  have hlabel (k l : χ) (s t : Bool)
      (hi : k.1 = l.1) (hj : k.2.1 = l.2.1) (hp : (pt k s).1 = (pt l t).1) :
      (k, s) = (l, t) := by
    rcases k with ⟨i, j, a⟩
    rcases l with ⟨i', j', b⟩
    change i = i' at hi
    change j = j' at hj
    subst i'
    subst j'
    have he : signToInt s = signToInt t := by
      calc
        signToInt s = sig i j (pt ⟨i, j, a⟩ s) := (hsign (⟨i, j, a⟩ : χ) s).symm
        _ = sig i j (pt ⟨i, j, b⟩ t) := congrArg (sig i j) (Subtype.ext hp)
        _ = signToInt t := hsign (⟨i, j, b⟩ : χ) t
    have hst : s = t := by cases s <;> cases t <;> simp [signToInt] at he ⊢
    subst t
    cases s
    · change (e i j a).1.1 = (e i j b).1.1 at hp
      have hab : a = b := (e i j).injective (Subtype.ext (Subtype.ext hp))
      subst b; rfl
    · change a.1.1 = b.1.1 at hp
      have hab : a = b := Subtype.ext (Subtype.ext hp)
      subst b; rfl
  let B (i : A.ι) : Set M := Set.range (A.belt i).core
  let T (j : A.κ) : Set M := Set.range (A.att j).core
  let J (i : A.ι) : Set A.κ := {j | (T j ∩ B i).Nonempty}
  let I (j : A.κ) : Set A.ι := {i | (B i ∩ T j).Nonempty}
  have hJ (i : A.ι) : (J i).Finite :=
    (A.R.locallyFinite_hiTube.subset A.att_core_subset_hiTube).finite_nonempty_inter_compact
      (isCompact_range (A.belt i).core.continuous)
  have hI (j : A.κ) : (I j).Finite :=
    (A.R.locallyFinite_loTube.subset A.belt_core_subset_loTube).finite_nonempty_inter_compact
      (isCompact_range (A.att j).core.continuous)
  have hfin_pos (i : A.ι) (j : A.κ) : Finite (Pos i j) :=
    (Set.toFinite _ : Set.Finite {q : X i j | q ∈ Ex i j ∧ sig i j q = 1}).to_subtype
  have hmeet (i : A.ι) (j : A.κ) (q : Pos i j) : j ∈ J i ∧ i ∈ I j := by
    have hEq : (A.belt i).core q.1.1.1 = (A.att j).core q.1.1.2 := q.1.2
    exact ⟨⟨_, ⟨_, hEq.symm⟩, ⟨_, rfl⟩⟩, ⟨_, ⟨_, rfl⟩, ⟨_, hEq.symm⟩⟩⟩
  have hfinX (i : A.ι) : {k : χ | k.1 = i}.Finite := by
    letI : Finite (J i) := (hJ i).to_subtype
    letI : ∀ j : J i, Finite (Pos i j.1) := fun j => hfin_pos i j.1
    let f (q : Σ j : J i, Pos i j.1) : χ := ⟨i, q.1.1, q.2⟩
    refine (Set.finite_range f).subset ?_
    rintro ⟨a, j, q⟩ h
    change a = i at h
    subst a
    exact ⟨⟨⟨j, (hmeet i j q).1⟩, q⟩, rfl⟩
  have hfinY (j : A.κ) : {k : χ | k.2.1 = j}.Finite := by
    letI : Finite (I j) := (hI j).to_subtype
    letI : ∀ i : I j, Finite (Pos i.1 j) := fun i => hfin_pos i.1 j
    let f (q : Σ i : I j, Pos i.1 j) : χ := ⟨q.1.1, j, q.2⟩
    refine (Set.finite_range f).subset ?_
    rintro ⟨i, b, q⟩ h
    change b = j at h
    subst b
    exact ⟨⟨⟨i, (hmeet i j q).2⟩, q⟩, rfl⟩
  refine ⟨χ, fun k => k.1, fun k => k.2.1, fun k s => (pt k s).1.1,
    fun k s => (pt k s).1.2, hhit, hsign, hx_diag, hy_diag, ?_, ?_, ?_, hfinX, hfinY⟩
  · intro i j a b hEq hne
    let q : X i j := ⟨(a,b), hEq⟩
    have hm : q ∈ Ex i j := hne
    rcases (hEx_bal i j).2.1 q hm with hpos | hneg
    · exact ⟨⟨i, j, ⟨q, hm, hpos⟩⟩, true, rfl, rfl⟩
    · let q' : Neg i j := ⟨q, hm, hneg⟩
      let k : χ := ⟨i, j, (e i j).symm q'⟩
      refine ⟨k, false, ?_, ?_⟩
      · change (i, (e i j ((e i j).symm q')).1.1.1) = (i, a)
        rw [Equiv.apply_symm_apply]
      · change (j, (e i j ((e i j).symm q')).1.1.2) = (j, b)
        rw [Equiv.apply_symm_apply]
  · rintro ⟨k,s⟩ ⟨l,t⟩ heq
    change (k.1, (pt k s).1.1) = (l.1, (pt l t).1.1) at heq
    have hi : k.1 = l.1 := congrArg Prod.fst heq
    have hx : (pt k s).1.1 = (pt l t).1.1 := congrArg (fun v : A.ι × SphereS2 => v.2) heq
    have h' : (A.belt k.1).core (pt k s).1.1 = (A.att l.2.1).core (pt l t).1.2 := by
      exact (congrArg₂ (fun i (q : SphereS2) => (A.belt i).core q) hi hx).trans (hhit l t)
    have hj := A.att_preimage_unique (hhit k s) h'
    exact hlabel k l s t hi (congrArg Prod.fst hj)
      (Prod.ext hx (congrArg (fun v : A.κ × SphereS2 => v.2) hj))
  · rintro ⟨k,s⟩ ⟨l,t⟩ heq
    change (k.2.1, (pt k s).1.2) = (l.2.1, (pt l t).1.2) at heq
    have hj : k.2.1 = l.2.1 := congrArg Prod.fst heq
    have hy : (pt k s).1.2 = (pt l t).1.2 := congrArg (fun v : A.κ × SphereS2 => v.2) heq
    have h' : (A.belt l.1).core (pt l t).1.1 = (A.att k.2.1).core (pt k s).1.2 := by
      exact (hhit l t).trans (congrArg₂ (fun j (q : SphereS2) => (A.att j).core q) hj hy).symm
    have hi := A.belt_preimage_unique (hhit k s) h'
    exact hlabel k l s t (congrArg Prod.fst hi) hj
      (Prod.ext (congrArg (fun v : A.ι × SphereS2 => v.2) hi) hy)

end

#print axioms BKKPR20Step2Data5D.att_preimage_unique
#print axioms BKKPR20Step2Data5D.belt_preimage_unique
#print axioms exists_excess_partition_finite_incidence_4d

end Poincare4DModern.Outer
