import MultiportNDRTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMultiportCoreNDR
open Set Metric Topology Function ContinuousMap unitInterval
open RelativeMappingCylinderCollapse

structure LocalNDR (B : Type*) [TopologicalSpace B] (A : Set B) where
  data : NDRData B A
  region : Set B
  core_subset : A ⊆ region
  motion_mem : ∀ t, MapsTo (fun b => data.motion (t,b)) region region
  motion_outside : ∀ t b, b ∉ region → data.motion (t,b) = b
  distance_outside : ∀ b, b ∉ region → data.distance b = 1

variable {B κ : Type*} [TopologicalSpace B] {A : κ → Set B}
variable (L : ∀ i, LocalNDR B (A i))

def listMotion (l : List κ) : C(I × B,B) :=
  l.foldr (fun i F => (L i).data.motion.comp
    ⟨fun p => (p.1,F p),continuous_fst.prodMk F.continuous⟩)
      ⟨Prod.snd,continuous_snd⟩

theorem listMotion_start (l : List κ) (b : B) : listMotion L l (0,b) = b := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (L i).data.motion (0,listMotion L l (0,b)) = b
    rw [ih,(L i).data.start]

theorem listMotion_fixed_of (l : List κ) (t : I) (b : B)
    (hb : ∀ i ∈ l, (L i).data.motion (t,b) = b) : listMotion L l (t,b) = b := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (L i).data.motion (t,listMotion L l (t,b)) = b
    rw [ih (fun j hj => hb j (List.mem_cons_of_mem i hj))]
    exact hb i (List.mem_cons_self)

variable (hd : Pairwise (fun i j => Disjoint (L i).region (L j).region))

include hd in
theorem listMotion_missing (l : List κ) (i : κ) (hi : i ∉ l) (t : I) (b : B)
    (hb : b ∈ (L i).region) : listMotion L l (t,b) = b := by
  apply listMotion_fixed_of
  intro j hj
  apply (L j).motion_outside
  intro hjb
  exact Set.disjoint_left.mp (hd (show i ≠ j from fun h => hi (h ▸ hj))) hb hjb

include hd in
theorem listMotion_region (l : List κ) (hl : l.Nodup) (i : κ) (hi : i ∈ l)
    (t : I) (b : B) (hb : b ∈ (L i).region) :
    listMotion L l (t,b) = (L i).data.motion (t,b) := by
  classical
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    have hn := List.nodup_cons.mp hl
    change (L j).data.motion (t,listMotion L l (t,b)) = (L i).data.motion (t,b)
    by_cases hji : j = i
    · subst j
      rw [listMotion_missing L hd l i hn.1 t b hb]
    · have hil : i ∈ l := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      rw [ih hn.2 hil]
      apply (L j).motion_outside
      intro hmem
      exact Set.disjoint_left.mp (hd (Ne.symm hji)) ((L i).motion_mem t hb) hmem

variable [Fintype κ]

def familyDistance : C(B,I) where
  toFun b := ∏ i, (L i).data.distance b
  continuous_toFun := continuous_finsetProd _ (fun i _ => (L i).data.distance.continuous)

def familyMotion : C(I × B,B) := listMotion L (Finset.univ.toList)

include hd in
theorem familyMotion_region (i : κ) (t : I) (b : B) (hb : b ∈ (L i).region) :
    familyMotion L (t,b) = (L i).data.motion (t,b) :=
  listMotion_region L hd _ (Finset.nodup_toList _) i (by simp) t b hb

include hd in
theorem familyDistance_region (i : κ) (b : B) (hb : b ∈ (L i).region) :
    familyDistance L b = (L i).data.distance b := by
  classical
  change (∏ j, (L j).data.distance b) = _
  apply Finset.prod_eq_single i
  · intro j _ hji
    apply (L j).distance_outside
    intro hjb
    exact Set.disjoint_left.mp (hd (Ne.symm hji)) hb hjb
  · simp

theorem familyDistance_zero_iff (b : B) :
    familyDistance L b = 0 ↔ ∃ i, b ∈ A i := by
  classical
  change (∏ i, (L i).data.distance b) = 0 ↔ _
  simp only [Finset.prod_eq_zero_iff,Finset.mem_univ,true_and]
  exact exists_congr (fun i => (L i).data.zero_iff b)

include hd in
theorem familyMotion_fixed (t : I) (b : B) (hb : ∃ i, b ∈ A i) :
    familyMotion L (t,b) = b := by
  obtain ⟨i,hi⟩ := hb
  rw [familyMotion_region L hd i t b ((L i).core_subset hi)]
  exact (L i).data.fixed t b hi

include hd in
theorem familyMotion_finish (b : B) (hb : (familyDistance L b : ℝ) < 1) :
    ∃ i, familyMotion L (1,b) ∈ A i := by
  classical
  have hi : ∃ i, (L i).data.distance b ≠ 1 := by
    by_contra hn
    push Not at hn
    have he : familyDistance L b = 1 := by
      change (∏ i, (L i).data.distance b) = 1
      simp only [hn,Finset.prod_const_one]
    rw [he] at hb
    exact (lt_irrefl (1 : ℝ)) hb
  obtain ⟨i,hi⟩ := hi
  have hregion : b ∈ (L i).region := by
    by_contra hh
    exact hi ((L i).distance_outside b hh)
  have hlt : ((L i).data.distance b : ℝ) < 1 :=
    lt_of_le_of_ne ((L i).data.distance b).2.2 (fun h => hi (Subtype.ext h))
  refine ⟨i,?_⟩
  rw [familyMotion_region L hd i 1 b hregion]
  exact (L i).data.finish b hlt

def familyNDR : NDRData B {b | ∃ i, b ∈ A i} where
  distance := familyDistance L
  motion := familyMotion L
  zero_iff := familyDistance_zero_iff L
  start := listMotion_start L _
  fixed := familyMotion_fixed L hd
  finish := familyMotion_finish L hd

#print axioms familyNDR
end Poincare4D.ActualMultiportCoreNDR
