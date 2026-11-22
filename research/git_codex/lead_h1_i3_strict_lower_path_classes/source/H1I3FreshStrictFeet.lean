import H1I3SqueezedFamily
import H1I2Nov18FreshFeet
import Mathlib.Analysis.Convex.PathConnected

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3StrictLower
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem euclidean4_ball_infinite (x : Euclidean4) {r : ℝ} (hr : 0 < r) :
    (ball x r).Infinite := by
  obtain ⟨v,hv⟩ := exists_ne (0 : Euclidean4)
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let f := fun a : ℝ => x+a • v
  have hf : Injective f := fun a b e =>
    smul_left_injective ℝ hv (add_left_cancel e)
  apply Set.Infinite.mono _ ((Ioo_infinite (div_pos hr hnv)).image (f := f) hf.injOn)
  rintro _ ⟨a,ha,rfl⟩
  rw [mem_ball,dist_eq_norm]
  change ‖x+a • v-x‖ < r
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha.1]
  exact (lt_div_iff₀ hnv).mp ha.2

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- A small convex chart ball in the actual side supplies infinitely many
points joined through the same side and the prescribed open set. -/
theorem infinite_joined_in_side_chart {Z : Type} [TopologicalSpace Z] [ChartedSpace Euclidean4 Z]
    (f : C(Z,W U)) (hf : Injective f) {G : Set (W U)} (hG : IsOpen G)
    (a : Z) (ha : f a ∈ G) :
    {y | y ∈ G ∧ JoinedIn (G ∩ range f) (f a) y}.Infinite := by
  let e := chartAt Euclidean4 a
  have hae : a ∈ e.source := mem_chart_source Euclidean4 a
  let O := e.target ∩ e.symm ⁻¹' (f ⁻¹' G)
  have hO : IsOpen O :=
    e.symm.continuousOn.isOpen_inter_preimage e.open_target (hG.preimage f.continuous)
  have hca : e a ∈ O := ⟨e.map_source hae,by
    change f (e.symm (e a)) ∈ G
    rw [e.left_inv hae]
    exact ha⟩
  obtain ⟨r,hr,hrO⟩ := Metric.isOpen_iff.mp hO (e a) hca
  let B := ball (e a) r
  let g := fun x => f (e.symm x)
  have hginj : InjOn g B := by
    intro x hx y hy he
    have ex : x ∈ e.target := (hrO hx).1
    have ey : y ∈ e.target := (hrO hy).1
    have h := congrArg e (hf he)
    exact (e.right_inv ex).symm.trans (h.trans (e.right_inv ey))
  have hcont : ContinuousOn g B :=
    f.continuous.comp_continuousOn (e.symm.continuousOn.mono (fun x hx => (hrO hx).1))
  have heq : g (e a) = f a := congrArg f (e.left_inv hae)
  have hB : e a ∈ B := mem_ball_self hr
  apply Set.Infinite.mono _ ((euclidean4_ball_infinite (e a) hr).image (f := g) hginj)
  rintro y ⟨z,hz,rfl⟩
  refine ⟨(hrO hz).2,?_⟩
  have hj := ((convex_ball (e a) r).isPathConnected ⟨e a,hB⟩).joinedIn (e a) hB z hz
  have him := hj.map hcont
  rw [heq] at him
  apply him.mono
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨(hrO hv).2,⟨e.symm v,rfl⟩⟩

theorem infinite_actual_strict_feet {X B : Set (W U)} (N : NeatFrontier U X)
    (hB : IsOpen B) (s : Side) {w : W U} (hwX : w ∈ X) (hwB : w ∈ B)
    (hwS : w ∈ sideSet U s) :
    {z | N.c < N.ρ z ∧ JoinedIn (X ∩ (B ∩ sideSet U s)) w z}.Infinite := by
  have hlow : N.c ≤ N.ρ w := (Set.ext_iff.mp N.eq w).mp hwX
  by_cases hstrict : N.c < N.ρ w
  · let G : Set (W U) := {z | N.c < N.ρ z} ∩ B
    have hG : IsOpen G := (isOpen_lt continuous_const N.smooth.continuous).inter hB
    have hmem : w ∈ G := ⟨hstrict,hwB⟩
    have hinf : {z | z ∈ G ∧ JoinedIn (G ∩ sideSet U s) w z}.Infinite := by
      cases s with
      | bottom =>
        obtain ⟨a,rfl⟩ := hwS
        exact infinite_joined_in_side_chart (bottom (U : Set P))
          (fun x y h => congrArg (fun w : W U => w.val.1) h) hG a hmem
      | top =>
        obtain ⟨a,rfl⟩ := hwS
        exact infinite_joined_in_side_chart (Z := ↥U) (top (U : Set P))
          (fun x y h => Subtype.ext (congrArg (fun w : W U => w.val.1) h)) hG a hmem
    apply Set.Infinite.mono _ hinf
    intro z hz
    refine ⟨hz.1.1,hz.2.mono ?_⟩
    intro v hv
    have hs : N.c < N.ρ v := hv.1.1
    exact ⟨(Set.ext_iff.mp N.eq v).mpr hs.le,hv.1.2,hv.2⟩
  · have hlevel : N.ρ w = N.c := le_antisymm (le_of_not_gt hstrict) hlow
    have hfront : w ∈ frontier X := by
      rw [neat_frontier_eq N]
      exact hlevel
    exact H1I2.infinite_strict_side_feet N hB s hfront hwB hwS

/-- Tags distinguish both ends of every original path. No new endpoint
coincides with an old one. The actual connecting paths stay in all three sets. -/
structure TaggedStrictFeet {ι : Type} {X B : Set (W U)} (N : NeatFrontier U X)
    (s : Side) (p q : ι → W U) where
  foot : ι × Bool → W U
  inj : Injective foot
  fresh : ∀ j, foot j ∉ range p ∪ range q
  strict : ∀ j, N.c < N.ρ (foot j)
  left : ∀ i, Path (foot (i,false)) (p i)
  right : ∀ i, Path (q i) (foot (i,true))
  left_mem : ∀ i t, left i t ∈ X ∩ (B ∩ sideSet U s)
  right_mem : ∀ i t, right i t ∈ X ∩ (B ∩ sideSet U s)

theorem finite_tagged_strict_feet {ι : Type} [Finite ι] {X B : Set (W U)}
    (N : NeatFrontier U X) (hB : IsOpen B) (s : Side) (p q : ι → W U)
    (hp : ∀ i, p i ∈ X ∩ (B ∩ sideSet U s))
    (hq : ∀ i, q i ∈ X ∩ (B ∩ sideSet U s)) :
    Nonempty (TaggedStrictFeet (B := B) N s p q) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
    letI := hempty
    exact ⟨⟨fun j => isEmptyElim j.1,fun i _ _ => isEmptyElim i.1,
      fun i => isEmptyElim i.1,fun i => isEmptyElim i.1,
      fun i => isEmptyElim i,fun i => isEmptyElim i,
      fun i => isEmptyElim i,fun i => isEmptyElim i⟩⟩
  | inr hne =>
    letI : Nonempty (W U) := ⟨p (Classical.choice hne)⟩
    let K := range p ∪ range q
    have hK : K.Finite := (finite_range p).union (finite_range q)
    let old (j : ι × Bool) := if j.2 then q j.1 else p j.1
    have hold (j : ι × Bool) : old j ∈ X ∩ (B ∩ sideSet U s) := by
      rcases j with ⟨i,e⟩
      cases e
      · simpa [old] using hp i
      · simpa [old] using hq i
    let choices (j : ι × Bool) := {w | N.c < N.ρ w ∧
      JoinedIn (X ∩ (B ∩ sideSet U s)) (old j) w} \ K
    have hchoices (j : ι × Bool) : (choices j).Infinite :=
      (infinite_actual_strict_feet N hB s (hold j).1 (hold j).2.1 (hold j).2.2).sdiff hK
    obtain ⟨f,hfinj,hf⟩ := H1I2.injective_choice_of_infinite choices hchoices
    have hleft (i : ι) : JoinedIn (X ∩ (B ∩ sideSet U s)) (f (i,false)) (p i) := by
      simpa [old] using ((hf (i,false)).1.2).symm
    have hright (i : ι) : JoinedIn (X ∩ (B ∩ sideSet U s)) (q i) (f (i,true)) := by
      simpa [old] using ((hf (i,true)).1.2)
    exact ⟨⟨f,hfinj,fun j => (hf j).2,fun j => (hf j).1.1,
      fun i => (hleft i).somePath,fun i => (hright i).somePath,
      fun i => (hleft i).somePath_mem,fun i => (hright i).somePath_mem⟩⟩

end Poincare4D.H1.Handle.I3StrictLower
