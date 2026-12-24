import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuidedExcessArcs5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_CollarNeighborhoods5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Physical compact Whitney circles from the finite incident spherical strips.
All forbidden point sets are forced by the actual original spheres and their
geometric duals. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

lemma Step3GeometricDualPackage_A7.core_avoid_duals_of_ne_sdual
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι κ : Type} {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    (G : Step3GeometricDualPackage_A7 belt att)
    (hinj : ∀ i, Function.Injective (SmoothOuterCollarSystem.sph belt att i).core)
    (i : ι ⊕ κ) (x : SphereS2) (hx : x ≠ G.s_dual i) :
    (SmoothOuterCollarSystem.sph belt att i).core x ∉ ⋃ j, Set.range (G.dual j).core := by
  rintro hm
  obtain ⟨j,v,hv⟩ := Set.mem_iUnion.mp hm
  have hcore : (G.dual j).core v ∈ ⋃ a, Set.range (SmoothOuterCollarSystem.sph belt att a).core :=
    Set.mem_iUnion.mpr ⟨i,x,hv.symm⟩
  have hp := G.unique_hit_sph j v hcore
  have he : (SmoothOuterCollarSystem.sph belt att j).core (G.s_dual j) =
      (SmoothOuterCollarSystem.sph belt att i).core x := by
    rw [G.hit j, ← hp]
    exact hv
  by_cases hj : j = i
  · subst j
    exact hx ((hinj i he).symm)
  · exact G.hit_out_sph j (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨fun h => hj h.symm, x, he.symm⟩⟩)

lemma Step3GeometricDualPackage_A7.sdual_not_mixed_point
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι κ : Type} {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    (G : Step3GeometricDualPackage_A7 belt att)
    (i : ι) (j : κ) (x y : SphereS2)
    (h : (belt i).core x = (att j).core y) :
    x ≠ G.s_dual (Sum.inl i) ∧ y ≠ G.s_dual (Sum.inr j) := by
  constructor
  · intro he
    subst x
    apply G.hit_out_sph (Sum.inl i)
    exact Set.mem_iUnion.mpr ⟨Sum.inr j,Set.mem_iUnion.mpr ⟨by simp,y,h.symm⟩⟩
  · intro he
    subst y
    apply G.hit_out_sph (Sum.inr j)
    exact Set.mem_iUnion.mpr ⟨Sum.inl i,Set.mem_iUnion.mpr ⟨by simp,x,h⟩⟩

section Physical

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ_in : ControlRadius}
  {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ_in}
  {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {orient : SmoothOrientation4D M}
  (A : BKKPR20Step2Data5D hU Wctrl orient)
  (G : Step3GeometricDualPackage_A7 A.belt A.att)
  (θ_S θ_T : A.ι → SphereS2) (p : A.ι → M)
  (hpS : ∀ i, (A.belt i).core (θ_S i) = p i)
  (hpT : ∀ i, (A.att (A.perm i)).core (θ_T i) = p i)

-- Diagonal points and geometric-dual hit parameters are the only forbidden
-- points on each of the two original embedded families.
def step3BeltBad (i : A.ι) : Set SphereS2 := {θ_S i, G.s_dual (Sum.inl i)}
def step3AttBad (j : A.κ) : Set SphereS2 := {θ_T (A.perm.symm j), G.s_dual (Sum.inr j)}

variable {χ : Type}
    {pairX : χ → A.ι} {pairY : χ → A.κ}
    {x y : χ → Bool → SphereS2}

def step3BeltArcPt (X : Step3SphereArcStrips5D pairX x (step3BeltBad A G θ_S))
    (k : χ) (s : ℝ) : M := (A.belt (pairX k)).core (X.arcPt k s)

def step3AttArcPt (Y : Step3SphereArcStrips5D pairY y (step3AttBad A G θ_T))
    (k : χ) (s : ℝ) : M := (A.att (pairY k)).core (Y.arcPt k s)

def step3PhysicalCircle
    (X : Step3SphereArcStrips5D pairX x (step3BeltBad A G θ_S))
    (Y : Step3SphereArcStrips5D pairY y (step3AttBad A G θ_T))
    (k : χ) : Set M :=
  step3BeltArcPt A G θ_S X k '' Set.Icc (-1 : ℝ) 1 ∪
    step3AttArcPt A G θ_T Y k '' Set.Icc (-1 : ℝ) 1

include hpS hpT

/-- The chosen actual strips, one on each sheet, with precise crossing
control and neighborhoods of their compact circles. -/
theorem exists_step3_physicalWhitneyCircles_4d
    (hit : ∀ k b, (A.belt (pairX k)).core (x k b) = (A.att (pairY k)).core (y k b))
    (hx_diag : ∀ k b, x k b ≠ θ_S (pairX k))
    (hy_diag : ∀ k b, y k b ≠ θ_T (A.perm.symm (pairY k)))
    (cover : ∀ i j (a b : SphereS2), (A.belt i).core a = (A.att j).core b →
      (A.perm i = j → (a,b) ≠ (θ_S i, θ_T i)) →
      ∃ k s, (pairX k,x k s) = (i,a) ∧ (pairY k,y k s) = (j,b))
    (hx_inj : Function.Injective (fun q : χ × Bool => (pairX q.1, x q.1 q.2)))
    (hy_inj : Function.Injective (fun q : χ × Bool => (pairY q.1, y q.1 q.2)))
    (hx_fin : ∀ i, {k | pairX k = i}.Finite)
    (hy_fin : ∀ j, {k | pairY k = j}.Finite) :
    ∃ (X : Step3SphereArcStrips5D pairX x (step3BeltBad A G θ_S))
      (Y : Step3SphereArcStrips5D pairY y (step3AttBad A G θ_T)),
      let B := step3BeltArcPt A G θ_S X
      let T := step3AttArcPt A G θ_T Y
      let K := step3PhysicalCircle A G θ_S θ_T X Y
      (∀ k, Function.Injective (B k)) ∧ (∀ k, Function.Injective (T k)) ∧
      (∀ k s t, s ∈ Set.Icc (-1 : ℝ) 1 → t ∈ Set.Icc (-1 : ℝ) 1 →
        B k s = T k t → (s = -1 ∧ t = -1) ∨ (s = 1 ∧ t = 1)) ∧
      (∀ k, K k ∩ Set.range (A.belt (pairX k)).core ⊆ B k '' Set.Icc (-1 : ℝ) 1) ∧
      (∀ k, K k ∩ Set.range (A.att (pairY k)).core ⊆ T k '' Set.Icc (-1 : ℝ) 1) ∧
      (∀ k, IsCompact (K k)) ∧ (∀ k, (K k).Nonempty) ∧
      Pairwise (Disjoint on K) ∧
      (∀ k, K k ⊆ Set.range (A.belt (pairX k)).core ∪ Set.range (A.att (pairY k)).core) ∧
      (∀ k, Disjoint (K k) (step3WhitneyForbidden G p (pairX k) (pairY k))) ∧
      (∀ i j m, m ∈ Set.range (A.belt i).core ∩ Set.range (A.att j).core →
        ¬(A.perm i = j ∧ m = p i) → ∃ k, pairX k = i ∧ pairY k = j ∧ m ∈ K k) := by
  classical
  have hx_bad : ∀ k b, x k b ∉ step3BeltBad A G θ_S (pairX k) := by
    intro k b
    simp only [step3BeltBad, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hx_diag k b, (G.sdual_not_mixed_point _ _ _ _ (hit k b)).1⟩
  have hy_bad : ∀ k b, y k b ∉ step3AttBad A G θ_T (pairY k) := by
    intro k b
    simp only [step3AttBad, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hy_diag k b, (G.sdual_not_mixed_point _ _ _ _ (hit k b)).2⟩
  obtain ⟨X⟩ := exists_step3_sphereArcStrips_4d pairX x _ hx_fin hx_inj hx_bad
    (fun i => (Set.finite_singleton _).insert _)
  obtain ⟨Y⟩ := exists_step3_sphereArcStrips_4d pairY y _ hy_fin hy_inj hy_bad
    (fun j => (Set.finite_singleton _).insert _)
  let B := step3BeltArcPt A G θ_S X
  let T := step3AttArcPt A G θ_T Y
  let K := step3PhysicalCircle A G θ_S θ_T X Y
  have hXavoid (k : χ) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
      X.arcPt k s ≠ θ_S (pairX k) ∧ X.arcPt k s ≠ G.s_dual (Sum.inl (pairX k)) := by
    have h := Set.disjoint_left.mp (X.arcImage_avoid k) (show X.arcPt k s ∈ X.arcImage k from ⟨s,hs,rfl⟩)
    simp only [step3BeltBad, mem_insert_iff, mem_singleton_iff, not_or] at h
    exact h
  have hYavoid (k : χ) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
      Y.arcPt k s ≠ θ_T (A.perm.symm (pairY k)) ∧ Y.arcPt k s ≠ G.s_dual (Sum.inr (pairY k)) := by
    have h := Set.disjoint_left.mp (Y.arcImage_avoid k) (show Y.arcPt k s ∈ Y.arcImage k from ⟨s,hs,rfl⟩)
    simp only [step3AttBad, mem_insert_iff, mem_singleton_iff, not_or] at h
    exact h
  have B_inj (k : χ) : Function.Injective (B k) := (A.hbelt_inj _).comp (X.arcPt_injective k)
  have T_inj (k : χ) : Function.Injective (T k) := (A.hatt_inj _).comp (Y.arcPt_injective k)
  have B_cont (k : χ) : Continuous (B k) := (A.belt _).core.continuous.comp (X.arcPt_continuous k)
  have T_cont (k : χ) : Continuous (T k) := (A.att _).core.continuous.comp (Y.arcPt_continuous k)
  have B_end (k : χ) (b : Bool) :
      B k (if b then 1 else -1) = (A.belt (pairX k)).core (x k b) :=
    congrArg (A.belt (pairX k)).core (X.arcPt_endpoint k b)
  have T_end (k : χ) (b : Bool) :
      T k (if b then 1 else -1) = (A.att (pairY k)).core (y k b) :=
    congrArg (A.att (pairY k)).core (Y.arcPt_endpoint k b)
  have B_on_att (k : χ) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1)
      (j : A.κ) (b : SphereS2) (he : B k s = (A.att j).core b) :
      ∃ d : Bool, j = pairY k ∧ b = y k d ∧ s = (if d then 1 else -1) := by
    obtain ⟨l,d,hx,hy⟩ := cover (pairX k) j (X.arcPt k s) b he
      (fun _ h => (hXavoid k s hs).1 (congrArg Prod.fst h))
    have heq := X.arcPt_eq_other_endpoint (congrArg Prod.fst hx).symm s hs d
      (congrArg Prod.snd hx).symm
    rw [← heq.1] at hy
    exact ⟨d,(congrArg Prod.fst hy).symm,(congrArg Prod.snd hy).symm,heq.2⟩
  have T_on_belt (k : χ) (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1)
      (i : A.ι) (a : SphereS2) (he : (A.belt i).core a = T k t) :
      ∃ d : Bool, i = pairX k ∧ a = x k d ∧ t = (if d then 1 else -1) := by
    obtain ⟨l,d,hx,hy⟩ := cover i (pairY k) a (Y.arcPt k t) he (fun h h' => by
      have hi := (A.perm.symm_apply_eq.mpr h.symm)
      exact (hYavoid k t ht).1 ((congrArg Prod.snd h').trans (congrArg θ_T hi).symm))
    have heq := Y.arcPt_eq_other_endpoint (congrArg Prod.fst hy).symm t ht d
      (congrArg Prod.snd hy).symm
    rw [← heq.1] at hx
    exact ⟨d,(congrArg Prod.fst hx).symm,(congrArg Prod.snd hx).symm,heq.2⟩
  have cross_eq (k l : χ) (s t : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1)
      (ht : t ∈ Set.Icc (-1 : ℝ) 1) (h : B k s = T l t) :
      k = l ∧ s = t ∧ (s = -1 ∨ s = 1) := by
    obtain ⟨b,hj,hp,hs'⟩ := B_on_att k s hs (pairY l) (Y.arcPt l t) h
    have hh := Y.arcPt_eq_other_endpoint hj t ht b hp
    exact ⟨hh.1.symm,hs'.trans hh.2.symm,by cases b <;> simp [hs']⟩
  have hB_pw : Pairwise (Disjoint on fun k => B k '' Set.Icc (-1 : ℝ) 1) := by
    intro k l hne
    change Disjoint (B k '' Set.Icc (-1 : ℝ) 1) (B l '' Set.Icc (-1 : ℝ) 1)
    rw [Set.disjoint_left]
    rintro m ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    by_cases hkl : pairX k = pairX l
    · have he' : (A.belt (pairX k)).core (X.arcPt l t) = (A.belt (pairX k)).core (X.arcPt k s) := by
        change (A.belt (pairX l)).core (X.arcPt l t) = (A.belt (pairX k)).core (X.arcPt k s) at he
        rwa [← hkl] at he
      exact Set.disjoint_left.mp (X.arcImage_disjoint hne hkl) ⟨s,hs,rfl⟩
        ⟨t,ht,A.hbelt_inj _ he'⟩
    · exact Set.disjoint_left.mp ((A.R.disjoint_loTube hkl).mono
        (A.belt_core_subset_loTube _) (A.belt_core_subset_loTube _))
        ⟨X.arcPt k s,rfl⟩ ⟨X.arcPt l t,he⟩
  have hT_pw : Pairwise (Disjoint on fun k => T k '' Set.Icc (-1 : ℝ) 1) := by
    intro k l hne
    change Disjoint (T k '' Set.Icc (-1 : ℝ) 1) (T l '' Set.Icc (-1 : ℝ) 1)
    rw [Set.disjoint_left]
    rintro m ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    by_cases hkl : pairY k = pairY l
    · have he' : (A.att (pairY k)).core (Y.arcPt l t) = (A.att (pairY k)).core (Y.arcPt k s) := by
        change (A.att (pairY l)).core (Y.arcPt l t) = (A.att (pairY k)).core (Y.arcPt k s) at he
        rwa [← hkl] at he
      exact Set.disjoint_left.mp (Y.arcImage_disjoint hne hkl) ⟨s,hs,rfl⟩
        ⟨t,ht,A.hatt_inj _ he'⟩
    · exact Set.disjoint_left.mp ((A.R.disjoint_hiTube hkl).mono
        (A.att_core_subset_hiTube _) (A.att_core_subset_hiTube _))
        ⟨Y.arcPt k s,rfl⟩ ⟨Y.arcPt l t,he⟩
  have B_avoid_diag (k : χ) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
      B k s ∉ Set.range p := by
    rintro ⟨i,he⟩
    have hi : pairX k = i := by
      by_contra hne
      exact Set.disjoint_left.mp ((A.R.disjoint_loTube hne).mono
        (A.belt_core_subset_loTube _) (A.belt_core_subset_loTube _))
        ⟨X.arcPt k s,rfl⟩ ⟨θ_S i,(hpS i).trans he⟩
    rw [← hi] at he
    exact (hXavoid k s hs).1 ((A.hbelt_inj _) ((hpS _).trans he)).symm
  have T_avoid_diag (k : χ) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
      T k s ∉ Set.range p := by
    rintro ⟨i,he⟩
    have hi : pairY k = A.perm i := by
      by_contra hne
      exact Set.disjoint_left.mp ((A.R.disjoint_hiTube hne).mono
        (A.att_core_subset_hiTube _) (A.att_core_subset_hiTube _))
        ⟨Y.arcPt k s,rfl⟩ ⟨θ_T i,(hpT i).trans he⟩
    have hi' : A.perm.symm (pairY k) = i := A.perm.symm_apply_eq.mpr hi
    have hh := (hpT i).trans he
    rw [← hi] at hh
    exact (hYavoid k s hs).1 (((A.hatt_inj _) hh).symm.trans (congrArg θ_T hi').symm)
  refine ⟨X,Y,B_inj,T_inj,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k s t hs ht h
    obtain ⟨_,hst,h⟩ := cross_eq k k s t hs ht h
    rcases h with rfl|rfl
    · exact Or.inl ⟨rfl,hst.symm⟩
    · exact Or.inr ⟨rfl,hst.symm⟩
  · rintro k m ⟨hm,a,ha⟩
    rcases hm with hm | ⟨t,ht,he⟩
    · exact hm
    obtain ⟨b,_,ha',ht'⟩ := T_on_belt k t ht _ a (ha.trans he.symm)
    refine ⟨if b then 1 else -1, by cases b <;> norm_num, ?_⟩
    change B k (if b then 1 else -1) = m
    rw [B_end,← ha',ha]
  · rintro k m ⟨hm,a,ha⟩
    rcases hm with ⟨s,hs,he⟩ | hm
    · obtain ⟨b,_,ha',hs'⟩ := B_on_att k s hs _ a (he.trans ha.symm)
      refine ⟨if b then 1 else -1, by cases b <;> norm_num, ?_⟩
      change T k (if b then 1 else -1) = m
      rw [T_end,← ha',ha]
    · exact hm
  · intro k
    exact (isCompact_Icc.image (B_cont k)).union (isCompact_Icc.image (T_cont k))
  · intro k
    exact ⟨B k 0,Or.inl ⟨0,by norm_num,rfl⟩⟩
  · intro k l hne
    change Disjoint (K k) (K l)
    rw [Set.disjoint_left]
    rintro _ (⟨s,hs,rfl⟩|⟨t,ht,rfl⟩) (⟨u,hu,he⟩|⟨v,hv,he⟩)
    · exact Set.disjoint_left.mp (hB_pw hne) ⟨s,hs,rfl⟩ ⟨u,hu,he⟩
    · exact hne (cross_eq k l s v hs hv he.symm).1
    · exact hne (cross_eq l k u t hu ht he).1.symm
    · exact Set.disjoint_left.mp (hT_pw hne) ⟨t,ht,rfl⟩ ⟨v,hv,he⟩
  · intro k m hm
    rcases hm with ⟨s,_,rfl⟩ | ⟨t,_,rfl⟩
    · exact Or.inl ⟨X.arcPt k s,rfl⟩
    · exact Or.inr ⟨Y.arcPt k t,rfl⟩
  · intro k
    rw [Set.disjoint_left]
    rintro m (⟨s,hs,rfl⟩|⟨t,ht,rfl⟩) hbad
    · rcases hbad with (hd | hd) | (hd | hd)
      · exact B_avoid_diag k s hs hd
      · exact G.core_avoid_duals_of_ne_sdual A.combinedSphere_injective _ _
          (hXavoid k s hs).2 hd
      · obtain ⟨i,hm⟩ := Set.mem_iUnion.mp hd
        exact Set.disjoint_left.mp ((A.R.disjoint_loTube (Ne.symm i.2)).mono
          (A.belt_core_subset_loTube _) (A.belt_core_subset_loTube _))
          ⟨X.arcPt k s,rfl⟩ hm
      · obtain ⟨j,b,hb⟩ := Set.mem_iUnion.mp hd
        obtain ⟨d,hj,_,_⟩ := B_on_att k s hs j.1 b hb.symm
        exact j.2 hj
    · rcases hbad with (hd | hd) | (hd | hd)
      · exact T_avoid_diag k t ht hd
      · exact G.core_avoid_duals_of_ne_sdual A.combinedSphere_injective _ _
          (hYavoid k t ht).2 hd
      · obtain ⟨i,a,ha⟩ := Set.mem_iUnion.mp hd
        obtain ⟨d,hi,_,_⟩ := T_on_belt k t ht i.1 a ha
        exact i.2 hi
      · obtain ⟨j,hm⟩ := Set.mem_iUnion.mp hd
        exact Set.disjoint_left.mp ((A.R.disjoint_hiTube (Ne.symm j.2)).mono
          (A.att_core_subset_hiTube _) (A.att_core_subset_hiTube _))
          ⟨Y.arcPt k t,rfl⟩ hm
  · rintro i j m ⟨⟨a,ha⟩,⟨b,hb⟩⟩ hnot
    obtain ⟨k,d,hx,hy⟩ := cover i j a b (ha.trans hb.symm) (fun h h' => by
      exact hnot ⟨h,ha.symm.trans ((congrArg (A.belt i).core (congrArg Prod.fst h')).trans (hpS i))⟩)
    refine ⟨k,congrArg Prod.fst hx,congrArg Prod.fst hy,Or.inl ?_⟩
    refine ⟨if d then 1 else -1,by cases d <;> norm_num,?_⟩
    change B k (if d then 1 else -1) = m
    have hi : pairX k = i := congrArg Prod.fst hx
    have he : x k d = a := congrArg Prod.snd hx
    rw [B_end,hi,he,ha]

end Physical
#print axioms exists_step3_physicalWhitneyCircles_4d
end Poincare4DModern.Outer
