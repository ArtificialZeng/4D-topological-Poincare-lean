import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuideTubeFamily5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_CanonicalPrepared5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual canonical Clifford arch hits lie on the attaching sphere in the
complement of every other sphere and every small closed Whitney collar.
Prepared disc cores are disjoint from all original sphere cores. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_det : ControlRadius} {ι κ χ : Type}
  {belt : ι → AnnularCInfFramedSphere M ∅} {att : κ → AnnularCInfFramedSphere M ∅}
  {perm : ι ≃ κ} {p : ι → M} {pairX : χ → ι} {pairY : χ → κ}
  (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) ι κ χ belt att perm p pairX pairY)

/-- The two model arch-hit points are outside the closed small Whitney box
but inside the enlarged model. -/
def step3CanonicalArchPt (R : ℝ) (b : Bool) : Euc4 :=
  archSheet4D (WithLp.toLp 2 ![(0:ℝ),(if b then -R else R)])

lemma step3CanonicalArchPt_thick {R : ℝ} (hR : 1<R) (hRmax : R<1+1/4096) (b : Bool) :
    step3CanonicalArchPt R b ∈ whitneyModelOuterThickOpen := by
  have hb : step3CanonicalArchPt R b ∈ whitneyModelBigCollar := by
    apply thinBox_1_4096_subset_bigCollar
    simp only [Set.mem_setOf_eq,step3CanonicalArchPt,archSheet4D,WithLp.ofLp_toLp,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
    norm_num
    cases b <;> nlinarith

  rw [← whitneyBigCollarTubeParam_image_Q3Closed_one] at hb
  exact whitneyBigCollarTubeParam_image_open_subset_outerThickOpen
    ((Set.image_mono (Set.prod_mono Subset.rfl (fun y hy =>
      lt_of_le_of_lt (show q3Gauge y ≤ 1 from hy) (by norm_num)))) hb)

lemma step3CanonicalArchPt_not_small {R : ℝ} (hR : 1<R) (b : Bool) :
    step3CanonicalArchPt R b ∉ whitneyModelOuterCollar := by
  rintro ⟨⟨_,_,hsq⟩,_⟩
  change (if b then -R else R)^2+(0:ℝ)^2≤1 at hsq
  cases b <;> simp at hsq <;> linarith [(abs_le.mp hsq).2]

lemma step3CanonicalArchPt_in_att {R : ℝ} (hR : 1<R) (hRmax : R<1+1/4096) (k : χ) (b : Bool) :
    C.φ k (step3CanonicalArchPt R b) ∈ Set.range (att (pairY k)).core := by
  have hth := step3CanonicalArchPt_thick hR hRmax b
  have h : C.φ k (step3CanonicalArchPt R b) ∈ Set.range (att (pairY k)).core ∩ (C.φ k '' whitneyModelOuterThickOpen) := by
    rw [C.φ_A_thick k]
    exact ⟨_,⟨hth,by norm_num [step3CanonicalArchPt,archSheet4D]⟩,rfl⟩
  exact h.1

lemma step3CanonicalArchPt_avoid_other {R : ℝ} (hR : 1<R) (hRmax : R<1+1/4096) (k : χ) (b : Bool) :
    C.φ k (step3CanonicalArchPt R b) ∉
      (⋃ j ∈ ({j : ι ⊕ κ | j ≠ Sum.inr (pairY k)} : Set (ι ⊕ κ)),
        Set.range (SmoothOuterCollarSystem.sph belt att j).core) := by
  classical
  intro hm
  obtain ⟨j,hj,hmem⟩ := mem_iUnion₂.mp hm
  have hth := step3CanonicalArchPt_thick hR hRmax b
  have himg : C.φ k (step3CanonicalArchPt R b) ∈ C.φ k '' whitneyModelOuterThickOpen := ⟨_,hth,rfl⟩
  cases j with
  | inl i =>
    by_cases hi : i=pairX k
    · subst i
      have hB : C.φ k (step3CanonicalArchPt R b) ∈
          C.φ k '' {z ∈ whitneyModelOuterThickOpen | z 1=1 ∧ z 2=0} := by
        rw [← C.φ_B_thick k]; exact ⟨hmem,himg⟩
      obtain ⟨z,⟨hz,hz1,hz2⟩,he⟩ := hB
      have hze : z=step3CanonicalArchPt R b := congrArg Subtype.val
        ((C.φ_open k).injective (show C.φ k (⟨z,hz⟩ : whitneyModelOuterThickOpen).1 =
          C.φ k (⟨_,hth⟩ : whitneyModelOuterThickOpen).1 from he))
      rw [hze] at hz1
      norm_num [step3CanonicalArchPt,archSheet4D] at hz1
    · exact Set.disjoint_left.mp (C.φ_otherB_thick k i hi) hmem himg
  | inr j =>
    have hj' : j ≠ pairY k := fun h => hj (congrArg Sum.inr h)
    exact Set.disjoint_left.mp (C.φ_otherA_thick k j hj') hmem himg

lemma step3CanonicalArchPt_avoid_small {R : ℝ} (hR : 1<R) (hRmax : R<1+1/4096) (k : χ) (b : Bool) :
    C.φ k (step3CanonicalArchPt R b) ∉ ⋃ l, C.φ l '' whitneyModelOuterCollar := by
  classical
  intro hm
  obtain ⟨l,hl⟩ := mem_iUnion.mp hm
  obtain ⟨z,hz,he⟩ := hl
  have hzth := whitneyModelOuterCollar_subset_outerThickOpen' hz
  have hbth := step3CanonicalArchPt_thick hR hRmax b
  by_cases hkl : l=k
  · subst l
    have hze : z=step3CanonicalArchPt R b := congrArg Subtype.val
      ((C.φ_open k).injective (show C.φ k (⟨z,hzth⟩ : whitneyModelOuterThickOpen).1 =
          C.φ k (⟨_,hbth⟩ : whitneyModelOuterThickOpen).1 from he))
    exact step3CanonicalArchPt_not_small hR b (hze ▸ hz)
  · exact Set.disjoint_left.mp (C.φ_pw hkl) ⟨z,hzth,he⟩ ⟨_,hbth,rfl⟩

/-- All canonical arch-hit points from all collars and both polar caps are
pairwise distinct (even before applying the sphere inverse). -/
theorem step3CanonicalArchPt_global_injective {R : ℝ} (hR : 1<R) (hRmax : R<1+1/4096) :
    Function.Injective (fun q : χ × Bool => C.φ q.1 (step3CanonicalArchPt R q.2)) := by
  classical
  rintro ⟨k,b⟩ ⟨l,d⟩ h
  have hbt := step3CanonicalArchPt_thick hR hRmax b
  have hdt := step3CanonicalArchPt_thick hR hRmax d
  have hkl : k=l := by
    by_contra hne
    exact Set.disjoint_left.mp (C.φ_pw hne) ⟨_,hbt,rfl⟩ ⟨_,hdt,h.symm⟩
  subst l
  have h0 : step3CanonicalArchPt R b = step3CanonicalArchPt R d := congrArg Subtype.val
    ((C.φ_open k).injective (show C.φ k (⟨_,hbt⟩ : whitneyModelOuterThickOpen).1 =
      C.φ k (⟨_,hdt⟩ : whitneyModelOuterThickOpen).1 from h))
  have h2 : (if b then -R else R) = (if d then -R else R) := congrArg (fun z : Euc4 => z 2) h0
  have hbd : b=d := by cases b <;> cases d <;> simp at h2 ⊢ <;> linarith
  exact Prod.ext rfl hbd

variable (S : AnnularSphereCollarDualSystem r δ_det (ι ⊕ κ) χ)
  (hS_sph : S.sph=SmoothOuterCollarSystem.sph belt att)
  (hS_col : ∀ k, S.colCore k=C.φ k '' whitneyModelOuterCollar)

include hS_sph hS_col

theorem exists_step3CanonicalArchGuidePoints {R : ℝ} (hR : 1<R) (hRmax : R<1+1/4096) :
    ∃ x : χ → Bool → SphereS2,
      (∀ k b, (S.sph (Sum.inr (pairY k))).core (x k b) = C.φ k (step3CanonicalArchPt R b)) ∧
      (∀ k b, x k b ∈ step3GuideRegion S (Sum.inr (pairY k))) ∧
      Function.Injective (fun q : χ × Bool => ((Sum.inr (pairY q.1) : ι ⊕ κ),x q.1 q.2)) := by
  classical
  have hex (k : χ) (b : Bool) : ∃ x : SphereS2,
      (S.sph (Sum.inr (pairY k))).core x = C.φ k (step3CanonicalArchPt R b) := by
    rw [hS_sph]; exact step3CanonicalArchPt_in_att C hR hRmax k b
  choose x hx using hex
  refine ⟨x,hx,?_,?_⟩
  · intro k b
    change (S.sph (Sum.inr (pairY k))).core (x k b) ∉ _ ∪ S.ObsCol
    rw [hx,hS_sph,AnnularSphereCollarDualSystem.ObsCol]
    intro hm
    rcases hm with hm|hm
    · exact step3CanonicalArchPt_avoid_other C hR hRmax k b hm
    · exact step3CanonicalArchPt_avoid_small C hR hRmax k b (by
        simpa only [hS_col] using hm)
  · rintro ⟨k,b⟩ ⟨l,d⟩ he
    apply step3CanonicalArchPt_global_injective C hR hRmax
    have hp : (Sum.inr (pairY k) : ι ⊕ κ) = Sum.inr (pairY l) := congrArg Prod.fst he
    have hx' : x k b=x l d := congrArg Prod.snd he
    change C.φ k (step3CanonicalArchPt R b)=C.φ l (step3CanonicalArchPt R d)
    rw [← hx k b,← hx l d,hp,hx']

omit hS_sph hS_col in
/-- The two canonical L hits are the only original-sphere collisions,
including after cap alignment and normal narrowing. -/
theorem step3CanonicalL_only_hits
    (L : χ → AnnularCInfFramedSphere M ∅) (lp : χ×Bool → SphereS2)
    {R : ℝ} (hR : 1<R) (hRmax : R<1+1/4096)
    (hKW : ∀ k w, (L k).core w ∈ C.K_W → (L k).core w ∈ Set.range (att (pairY k)).core)
    (hL_hit : ∀ q : χ×Bool, (L q.1).core (lp q)=C.φ q.1 (step3CanonicalArchPt R q.2))
    (hL_att : ∀ k w, (L k).core w∈Set.range (att (pairY k)).core → ∃ b : Bool, w=lp (k,b))
    (k : χ) (w : SphereS2) (i : ι⊕κ)
    (hh : (L k).core w∈Set.range (SmoothOuterCollarSystem.sph belt att i).core) :
    i=Sum.inr (pairY k) ∧ ∃ b : Bool, w=lp (k,b) := by
  classical
  have hhit := hKW k w (Or.inl (mem_iUnion.mpr ⟨i,hh⟩))
  obtain ⟨b,hb⟩ := hL_att k w hhit
  refine ⟨?_,b,hb⟩
  by_contra hne
  have hforbid := step3CanonicalArchPt_avoid_other C hR hRmax k b
  rw [hb,hL_hit (k,b)] at hh
  exact hforbid (mem_iUnion₂.mpr ⟨i,hne,hh⟩)

end

section PreparedDisc
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_det : ControlRadius} {ι κ χ : Type}
  {belt : ι → AnnularCInfFramedSphere M ∅} {att : κ → AnnularCInfFramedSphere M ∅}
  {perm : ι ≃ κ} {p : ι → M} {pairX : χ → ι} {pairY : χ → κ}
  {orient : SmoothOrientation4D M}
  {C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) ι κ χ belt att perm p pairX pairY}
  {S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι ⊕ κ) χ}
  (I : Step3PreparedNeckInput5D orient C S_big)
  (hSbig : S_big.sph=SmoothOuterCollarSystem.sph belt att)

include hSbig

/-- The actual selected Whitney disc core misses every original sphere,
including its prescribed boundary band. -/
theorem Step3PreparedNeckInput5D.disc_core_avoid_originalSpheres
    (k : χ) (u : ClosedD2) :
    (I.discCInf k).core u ∉ (⋃ i : ι ⊕ κ,Set.range (SmoothOuterCollarSystem.sph belt att i).core) := by
  classical
  have hφ_core_not_sph : ∀ u : Euc 2, 15 / 16 ≤ ‖u‖ → ‖u‖ ≤ 33 / 32 →
      C.φ k (whitneyInnerCoreEuc4 u) ∉ (⋃ i : ι ⊕ κ, Set.range (SmoothOuterCollarSystem.sph belt att i).core) := by
    intro u hlo hhi hmem
    have hthick : whitneyInnerCoreEuc4 u ∈ whitneyModelOuterThickOpen :=
      whitneyInnerCoreEuc4_mem_outerThickOpen (u := u) hlo (by linarith)
    rcases mem_iUnion.mp hmem with ⟨i, hi⟩
    cases i with
    | inl x =>
      by_cases hx : x = pairX k
      · subst hx
        have hB : C.φ k (whitneyInnerCoreEuc4 u) ∈
            C.φ k '' {z ∈ whitneyModelOuterThickOpen | z 1 = 1 ∧ z 2 = 0} := by
          rw [← C.φ_B_thick k]; exact ⟨hi, whitneyInnerCoreEuc4 u, hthick, rfl⟩
        rcases hB with ⟨z, ⟨hz_th, hz1, _⟩, hEq⟩
        have hz_eq : z = whitneyInnerCoreEuc4 u := congrArg Subtype.val
          ((C.φ_open k).injective (show C.φ k (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 =
            C.φ k (⟨whitneyInnerCoreEuc4 u, hthick⟩ : whitneyModelOuterThickOpen).1 from hEq))
        rw [hz_eq] at hz1
        have hu1_ge : -(33 / 32 : ℝ) ≤ u 1 := (abs_le.mp (by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (1 : Fin 2)).trans hhi)).1
        change 3 / 2 + (1 / 8 : ℝ) * u 1 = 1 at hz1
        linarith
      · exact Set.disjoint_left.mp (C.φ_otherB_thick k x hx) hi ⟨whitneyInnerCoreEuc4 u, hthick, rfl⟩
    | inr y =>
      by_cases hy : y = pairY k
      · subst hy
        have hA : C.φ k (whitneyInnerCoreEuc4 u) ∈
            C.φ k '' {z ∈ whitneyModelOuterThickOpen | z 1 = 2 - 2 * z 0 ^ 2 ∧ z 3 = 0} := by
          rw [← C.φ_A_thick k]; exact ⟨hi, whitneyInnerCoreEuc4 u, hthick, rfl⟩
        rcases hA with ⟨z, ⟨hz_th, hz1, _⟩, hEq⟩
        have hz_eq : z = whitneyInnerCoreEuc4 u := congrArg Subtype.val
          ((C.φ_open k).injective (show C.φ k (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 =
            C.φ k (⟨whitneyInnerCoreEuc4 u, hthick⟩ : whitneyModelOuterThickOpen).1 from hEq))
        rw [hz_eq] at hz1
        have hu0 : |u 0| ≤ 33 / 32 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (0 : Fin 2)).trans hhi
        have hu1 : |u 1| ≤ 33 / 32 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (1 : Fin 2)).trans hhi
        change 3 / 2 + (1 / 8 : ℝ) * u 1 = 2 - 2 * ((1 / 8 : ℝ) * u 0) ^ 2 at hz1
        nlinarith [(abs_le.mp hu0).1, (abs_le.mp hu0).2, (abs_le.mp hu1).2]
      · exact Set.disjoint_left.mp (C.φ_otherA_thick k y hy) hi ⟨whitneyInnerCoreEuc4 u, hthick, rfl⟩
  by_cases hu : ‖u.1‖ ≤ 63/64
  · intro hm
    apply I.disc_avoid_big k u hu
    left
    simpa only [AnnularSphereCollarDualSystem.ObsSph,hSbig] using hm
  · rw [I.disc_core_col k u (by linarith)]
    exact hφ_core_not_sph u.1 (by linarith) (by linarith [mem_closedBall_zero_iff.mp u.2])

end PreparedDisc
#print axioms exists_step3CanonicalArchGuidePoints
#print axioms Step3PreparedNeckInput5D.disc_core_avoid_originalSpheres
end Poincare4DModern.Outer
