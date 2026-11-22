import H1I2Nov18SideEmbedding
import H1I2Nov18FreshFeet

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem disjointSmoothSideReplacement_holds : DisjointSmoothSideReplacement U := by
  classical
  intro X N B hB j s A hA
  by_cases hzero : j = 0
  · subst j
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  letI : Nonempty (W U) := ⟨(A ⟨0,Nat.pos_of_ne_zero hzero⟩).source⟩
  let foot (z : Fin j × Bool) := if z.2 then (A z.1).target else (A z.1).source
  have horig (i : Fin j) : JoinedIn (B ∩ sideSet U (s i)) (A i).source (A i).target := by
    refine ⟨(A i).path,?_⟩
    intro t
    have ha := (A i).in_stratum
    rw [(hA i).1] at ha
    exact ⟨(hA i).2 ⟨t,rfl⟩,ha ⟨t,rfl⟩⟩
  let candidates (z : Fin j × Bool) := {w : W U | N.c < N.ρ w ∧
    JoinedIn (X ∩ (B ∩ sideSet U (s z.1))) (foot z) w}
  have hcan (z : Fin j × Bool) : (candidates z).Infinite := by
    obtain ⟨i,k⟩ := z
    cases k
    · exact infinite_strict_side_feet N hB (s i) (A i).source_frontier
        (horig i).source_mem.1 (horig i).source_mem.2
    · exact infinite_strict_side_feet N hB (s i) (A i).target_frontier
        (horig i).target_mem.1 (horig i).target_mem.2
  obtain ⟨v,hv,hfeet⟩ := injective_choice_of_infinite candidates hcan
  have hlinks (i : Fin j) : JoinedIn (B ∩ sideSet U (s i)) (v (i,false)) (v (i,true)) :=
    ((hfeet (i,false)).2.mono inter_subset_right).symm.trans
      ((horig i).trans ((hfeet (i,true)).2.mono inter_subset_right))
  let J (side : Side) := {i : Fin j // s i = side}
  have lift (side : Side) :
      ∃ f : J side → ℝ → W U,
        (∀ i, ContMDiff 𝓘(ℝ) nativeModel ∞ (f i) ∧
          f i 0 = v (i.val,false) ∧ f i 1 = v (i.val,true) ∧
          (∀ t ∈ Icc (0:ℝ) 1, f i t ∈ B ∩ sideSet U side) ∧ InjOn (f i) (Icc (0:ℝ) 1)) ∧
        Pairwise (fun i k => Disjoint (f i '' Icc (0:ℝ) 1) (f k '' Icc (0:ℝ) 1)) := by
    let v' (z : J side × Bool) := v (z.1.val,z.2)
    have hv' : Injective v' := by
      intro a b he
      have h := hv he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : Fin j × Bool => z.2) h)
    have hj (i : J side) : JoinedIn (B ∩ sideSet U side) (v' (i,false)) (v' (i,true)) :=
      by simpa only [i.property] using hlinks i.val
    let π : W U → P := fun w => w.val.1
    have hπ : Continuous π := continuous_fst.comp continuous_subtype_val
    cases side with
    | bottom =>
      have hb : IsEmbedding (bottom (U : Set P)) :=
        ⟨IsInducing.of_comp (bottom (U : Set P)).continuous hπ
            (show IsInducing (id : P → P) from IsInducing.id),
          fun _ _ h => congrArg π h⟩
      exact side_smooth_family (bottom (U : Set P)) hb ha_bottom_smooth hB v' hv' hj
    | top =>
      have hb : IsEmbedding (top (U : Set P)) :=
        ⟨IsInducing.of_comp (top (U : Set P)).continuous hπ
            (show IsInducing (Subtype.val : U → P) from IsEmbedding.subtypeVal.isInducing),
          fun _ _ h => Subtype.ext (congrArg π h)⟩
      exact side_smooth_family (M := U) (top (U : Set P)) hb ha_top_smooth hB v' hv' hj
  choose g hg hd using lift
  let f (i : Fin j) := g (s i) ⟨i,rfl⟩
  have hdata (i : Fin j) := hg (s i) ⟨i,rfl⟩
  refine ⟨f,?_,?_⟩
  · intro i
    obtain ⟨hsm,hp,hq,hstay,hin⟩ := hdata i
    refine ⟨hsm,hstay,hin,?_,?_,?_,?_⟩
    · change N.c < N.ρ (g (s i) ⟨i,rfl⟩ 0)
      rw [hp]; exact (hfeet (i,false)).1
    · change N.c < N.ρ (g (s i) ⟨i,rfl⟩ 1)
      rw [hq]; exact (hfeet (i,true)).1
    · change JoinedIn _ _ (g (s i) ⟨i,rfl⟩ 0)
      rw [hp]; exact (hfeet (i,false)).2
    · change JoinedIn _ _ (g (s i) ⟨i,rfl⟩ 1)
      rw [hq]; exact (hfeet (i,true)).2
  · intro i k hik
    by_cases he : s i = s k
    · let a : J (s i) := ⟨i,rfl⟩
      let b : J (s i) := ⟨k,he.symm⟩
      have hg_eq (side : Side) (ht : s k = side) : g side ⟨k,ht⟩ = f k := by
        subst side
        rfl
      have hb : g (s i) b = f k := hg_eq _ he.symm
      exact hb ▸ hd (s i) (show a ≠ b from fun h => hik (congrArg Subtype.val h))
    · have hdis : Disjoint (sideSet U (s i)) (sideSet U (s k)) := by
        generalize s i = a at he ⊢
        generalize s k = b at he ⊢
        cases a <;> cases b
        · exact False.elim (he rfl)
        · exact CappedBoundary.disjoint_ends U
        · exact (CappedBoundary.disjoint_ends U).symm
        · exact False.elim (he rfl)
      exact hdis.mono (by rintro _ ⟨t,ht,rfl⟩; exact ((hdata i).2.2.2.1 t ht).2)
        (by rintro _ ⟨t,ht,rfl⟩; exact ((hdata k).2.2.2.1 t ht).2)

theorem disjointPaths_holds : DisjointPaths U :=
  disjointPaths_of_disjointSmoothSideReplacement disjointSmoothSideReplacement_holds

theorem netInjectiveRouting_holds (R : OriginalRealization U) : NetInjectiveRouting R :=
  netInjectiveRouting_of_disjointPaths R disjointPaths_holds

theorem i2GeometryW_of_arc (R : OriginalRealization U) (hArc : ArcSiteLeaf U) :
    i2GeometryW R := i2GeometryW_of_arc_disjointPaths R hArc disjointPaths_holds
end Poincare4D.H1.Handle.H1I2
