import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2TradeHeightSchedule5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A finite coloring of controlled compact supports and its associated
height schedule. The block width and gaps are chosen from the incoming
spread once, independently of how many centers occur in any radial block. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

/-- Uniformly bounded compact supports anchored on a family with finite
radial sublevel sets can be grouped into compact blocks of finitely many
colors, with gaps larger than the given incoming spread within each color.
There is no bound on the number of original supports in a block.
Any prescribed nonempty open height band admits one strict subinterval
for each color. -/
theorem exists_w2_trade_radial_block_schedule
    {M ι : Type*} [TopologicalSpace M]
    (r : M → ℝ) (hr : Continuous r) (a : ι → ℝ)
    (ha : ∀ i, -1 ≤ a i)
    (hfin : ∀ s : ℝ, {i : ι | a i ≤ s}.Finite)
    (K : ι → Set M) (hK : ∀ i, IsCompact (K i))
    (d R : ℝ) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hKrad : ∀ i x, x ∈ K i → |r x - a i| ≤ d)
    {lo hi : ℝ} (hheight : lo < hi) :
    ∃ (N : ℕ) (block : ι → ℕ) (color : ι → Fin (N+1)) (row : ι → ℕ)
      (G : ℕ → ℕ → Set M) (A B : ℕ → ℕ → ℝ) (c : ℕ → ℝ),
      (∀ i, block i = (N+1) * row i + (color i).1 ∧
        (block i : ℝ) - 1 ≤ a i ∧ a i < (block i : ℝ)) ∧
      (∀ j m : ℕ, {i : ι | (color i).1 = j ∧ row i = m}.Finite) ∧
      (∀ j m : ℕ, G j m = ⋃ i ∈ {i : ι | (color i).1 = j ∧ row i = m}, K i) ∧
      (∀ i, K i ⊆ G (color i).1 (row i)) ∧
      (∀ j m : ℕ, IsCompact (G j m)) ∧
      LocallyFinite (fun p : ℕ × ℕ => G p.1 p.2) ∧
      (∀ j m : ℕ, A j m ≤ B j m) ∧
      (∀ j m : ℕ, B j m - A j m ≤ 2*d + 3) ∧
      (∀ j m : ℕ, B j m + R < A j (m+1)) ∧
      (∀ j m x, x ∈ G j m → A j m < r x ∧ r x < B j m) ∧
      Monotone c ∧ c 0 = lo ∧ c (N+1) = hi ∧ ∀ j : ℕ, c j < c (j+1) := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (R + 2*d + 3)
  let q := N+1
  have hq : 0 < q := Nat.succ_pos _
  have hqR : R+2*d+3 < (q:ℝ) := by dsimp [q]; push_cast; linarith
  let block : ι → ℕ := fun i => Nat.floor (a i + 1)
  let color : ι → Fin q := fun i => ⟨block i % q, Nat.mod_lt _ hq⟩
  let row : ι → ℕ := fun i => block i / q
  have hdecomp (i : ι) : block i = q * row i + (color i).1 := by
    change block i = q * (block i / q) + block i % q
    exact (Nat.div_add_mod _ _).symm
  have hbounds (i : ι) : (block i : ℝ)-1 ≤ a i ∧ a i < (block i : ℝ) := by
    have h₁ := Nat.floor_le (show 0 ≤ a i+1 by linarith [ha i])
    have h₂ := Nat.lt_floor_add_one (a i+1)
    change (block i : ℝ) ≤ a i+1 at h₁
    change a i+1 < (block i : ℝ)+1 at h₂
    exact ⟨by linarith,by linarith⟩
  let I : ℕ → ℕ → Set ι := fun j m => {i | (color i).1 = j ∧ row i = m}
  have hI_fin (j m : ℕ) : (I j m).Finite := by
    refine (hfin ((q:ℝ)*(m:ℝ)+(j:ℝ))).subset ?_
    intro i hi
    have hi' : (color i).1 = j ∧ row i = m := hi
    have heq : block i = q*m+j := by rw [hdecomp i,hi'.1,hi'.2]
    have heqr : (block i : ℝ) = (q:ℝ)*(m:ℝ)+(j:ℝ) := by exact_mod_cast heq
    exact (hbounds i).2.le.trans_eq heqr
  let G : ℕ → ℕ → Set M := fun j m => ⋃ i ∈ I j m, K i
  have hG_sub (i : ι) : K i ⊆ G (color i).1 (row i) := by
    intro x hx
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨rfl,rfl⟩,hx⟩⟩
  have hG_cpt (j m : ℕ) : IsCompact (G j m) :=
    (hI_fin j m).isCompact_biUnion fun i _ => hK i
  have hG_lf : LocallyFinite (fun p : ℕ × ℕ => G p.1 p.2) := by
    intro x
    let V : Set M := {y | r y < r x + 1}
    have hV : V ∈ 𝓝 x :=
      (isOpen_lt hr continuous_const).mem_nhds (show r x < r x+1 by linarith)
    let f : ι → ℕ × ℕ := fun i => ((color i).1,row i)
    refine ⟨V,hV,((hfin (r x+1+d)).image f).subset ?_⟩
    intro p hp
    obtain ⟨y,hyG,hyV⟩ := hp
    change y ∈ ⋃ i ∈ I p.1 p.2, K i at hyG
    obtain ⟨i,hyi⟩ := Set.mem_iUnion.mp hyG
    obtain ⟨hi,yhi⟩ := Set.mem_iUnion.mp hyi
    have hi' : (color i).1 = p.1 ∧ row i = p.2 := hi
    have hya := (abs_le.mp (hKrad i y yhi)).1
    have hyV' : r y < r x+1 := hyV
    exact ⟨i,by change a i ≤ r x+1+d;linarith,Prod.ext hi'.1 hi'.2⟩
  let A : ℕ → ℕ → ℝ := fun j m => (q:ℝ)*(m:ℝ)+(j:ℝ)-d-2
  let B : ℕ → ℕ → ℝ := fun j m => (q:ℝ)*(m:ℝ)+(j:ℝ)+d+1
  have hAB (j m : ℕ) : A j m ≤ B j m := by dsimp [A,B];linarith
  have hwidth (j m : ℕ) : B j m - A j m ≤ 2*d+3 := by dsimp [A,B];linarith
  have hgap (j m : ℕ) : B j m+R < A j (m+1) := by
    dsimp [A,B]
    push_cast
    nlinarith
  have hG_rad (j m : ℕ) (x : M) (hx : x ∈ G j m) : A j m < r x ∧ r x < B j m := by
    change x ∈ ⋃ i ∈ I j m, K i at hx
    obtain ⟨i,hxi'⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hi,hxi⟩ := Set.mem_iUnion.mp hxi'
    have hi' : (color i).1 = j ∧ row i = m := hi
    have heq : block i = q*m+j := by rw [hdecomp i,hi'.1,hi'.2]
    have heqr : (block i : ℝ) = (q:ℝ)*(m:ℝ)+(j:ℝ) := by exact_mod_cast heq
    have hai := hbounds i
    have hrad := abs_le.mp (hKrad i x hxi)
    dsimp [A,B]
    constructor <;> linarith [hai.1,hai.2,hrad.1,hrad.2]
  let c : ℕ → ℝ := fun j => lo + (hi-lo)/(q:ℝ) * (j:ℝ)
  have hq_pos : 0 < (q:ℝ) := by exact_mod_cast hq
  have hslope : 0 < (hi-lo)/(q:ℝ) := div_pos (sub_pos.mpr hheight) hq_pos
  have hcstrict : StrictMono c := by
    intro i j hij
    dsimp [c]
    have hcast : (i:ℝ) < (j:ℝ) := by exact_mod_cast hij
    linarith [mul_lt_mul_of_pos_left hcast hslope]
  have hc0 : c 0 = lo := by simp [c]
  have hcend : c (N+1) = hi := by
    change lo + (hi-lo)/(q:ℝ)*(q:ℝ) = hi
    rw [div_mul_cancel₀ _ hq_pos.ne']
    ring
  exact ⟨N,block,color,row,G,A,B,c,fun i => ⟨hdecomp i,hbounds i⟩,hI_fin,
    fun _ _ => rfl,hG_sub,hG_cpt,hG_lf,hAB,hwidth,hgap,hG_rad,
    hcstrict.monotone,hc0,hcend,fun j => hcstrict (Nat.lt_succ_self j)⟩

/-- Within a single finite radial block, arbitrarily many local edits can
be assigned disjoint smaller closed height intervals strictly inside
the color's open interval. The global number of colors is unchanged. -/
theorem w2_exists_disjoint_height_boxes_of_finite
    {ι : Type*} (I : Set ι) (hf : I.Finite) {a b : ℝ} (hab : a < b) :
    ∃ l u : I → ℝ, (∀ i, a < l i ∧ l i < u i ∧ u i < b) ∧
      Pairwise (fun i j => Disjoint (Set.Icc (l i) (u i)) (Set.Icc (l j) (u j))) := by
  classical
  letI : Fintype I := hf.fintype
  let n := Fintype.card I
  let e : I ≃ Fin n := Fintype.equivFin I
  let w : ℝ := (b-a)/((n:ℝ)+1)
  have hw : 0 < w := div_pos (sub_pos.mpr hab) (by positivity)
  have hwb : w*((n:ℝ)+1) = b-a := by
    dsimp [w]
    exact div_mul_cancel₀ _ (by positivity)
  let l : I → ℝ := fun i => a+w*(((e i).1:ℝ)+1/4)
  let u : I → ℝ := fun i => a+w*(((e i).1:ℝ)+3/4)
  have hbnd (i : I) : a < l i ∧ l i < u i ∧ u i < b := by
    have hii : ((e i).1:ℝ) < (n:ℝ) := by exact_mod_cast (e i).2
    have hi0 : 0 ≤ ((e i).1:ℝ) := by positivity
    refine ⟨?_,?_,?_⟩
    · dsimp [l]
      linarith [mul_pos hw (show 0 < ((e i).1:ℝ)+1/4 by linarith)]
    · dsimp [l,u]
      nlinarith
    · dsimp [u]
      have hlt := mul_lt_mul_of_pos_left
        (show ((e i).1:ℝ)+3/4 < (n:ℝ)+1 by linarith) hw
      linarith
  have hsep (i j : I) (hij : (e i).1 < (e j).1) : u i < l j := by
    have hh : ((e i).1:ℝ)+1 ≤ ((e j).1:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hij)
    have hlt := mul_lt_mul_of_pos_left
      (show ((e i).1:ℝ)+3/4 < ((e j).1:ℝ)+1/4 by linarith) hw
    dsimp [l,u]
    linarith
  refine ⟨l,u,hbnd,?_⟩
  intro i j hij
  have hneq : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Fin.ext h))
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · linarith [hsep i j hlt,hxi.2,hxj.1]
  · linarith [hsep j i hgt,hxj.2,hxi.1]

/-- The anchor hypotheses of the radial schedule are automatic for an
injectively indexed family of actual critical points. -/
theorem w2_trade_critical_anchors_finite
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} {ι : Type*}
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (p : ι → CappedInterior U) (hp : Function.Injective p)
    (hCrit : ∀ i, IsCriticalPt 5 (S.F_self ∘ Subtype.val) (p i)) :
    (∀ i, -1 ≤ S.r_sm (p i).1) ∧
      (∀ s : ℝ, {i : ι | S.r_sm (p i).1 ≤ s}.Finite) := by
  refine ⟨fun i => by linarith [S.r_sm_gt_neg_eighth (p i).1], fun s => ?_⟩
  refine ((S.crit_in_sublevel_finite s).preimage hp.injOn).subset ?_
  intro i hi
  exact ⟨hCrit i,hi⟩

#print axioms w2_trade_critical_anchors_finite
#print axioms exists_w2_trade_radial_block_schedule
#print axioms w2_exists_disjoint_height_boxes_of_finite
end Poincare4DModern.Outer
