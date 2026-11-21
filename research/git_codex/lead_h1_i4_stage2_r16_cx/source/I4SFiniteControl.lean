import I4SPathControl

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace Poincare4D.H1.Handle.I4S
open Path.Homotopic.Quotient

variable {A : Type*} [TopologicalSpace A]

def SidePaths (S K B : Set A) (hKB : K ⊆ B) {x y : K}
    (hx : x.val ∈ S) (hy : y.val ∈ S) (p : Path x y) : Prop :=
  ∃ δ : Path (⟨x.val,hx,hKB x.property⟩ : (S ∩ B : Set A)) ⟨y.val,hy,hKB y.property⟩,
    (p.map (subMap hKB).continuous).Homotopic
      (δ.map (subMap (inter_subset_right : S ∩ B ⊆ B)).continuous)

private theorem path_map_trans_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x y z : X} (p : Path x y) (q : Path y z) :
    (p.trans q).map f.continuous = (p.map f.continuous).trans (q.map f.continuous) := by
  exact Path.map_trans _ _ _

private theorem path_map_symm_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x y : X} (p : Path x y) :
    p.symm.map f.continuous = (p.map f.continuous).symm := rfl

/-- If the images of the finitely many generators come from the side, then
the image of the whole based group does. The basepoint is fixed on both maps. -/
theorem generated_loops_to_side {K S B : Set A} (hKB : K ⊆ B)
    {x : K} (hx : x.val ∈ S) (g : Finset (FundamentalGroup K x))
    (hgen : Subgroup.closure (g : Set (FundamentalGroup K x)) = ⊤)
    (rep : ∀ a : g, Path x x)
    (hrep : ∀ a : g, FundamentalGroup.fromPath (pmk (rep a)) = a.val)
    (hg : ∀ a : g, SidePaths S K B hKB hx hx (rep a))
    (p : Path x x) : SidePaths S K B hKB hx hx p := by
  let F := subMap hKB
  let G := subMap (inter_subset_right : S ∩ B ⊆ B)
  let y : (S ∩ B : Set A) := ⟨x.val,hx,hKB x.property⟩
  let f := FundamentalGroup.map F x
  let j : FundamentalGroup (S ∩ B : Set A) y →* FundamentalGroup B (F x) :=
    FundamentalGroup.map G y
  have hsubset : (g : Set (FundamentalGroup K x)) ⊆ j.range.comap f := by
    intro a ha
    obtain ⟨δ, hδ⟩ := hg ⟨a,ha⟩
    change f a ∈ j.range
    refine ⟨FundamentalGroup.fromPath (pmk δ), ?_⟩
    calc
      j (FundamentalGroup.fromPath (pmk δ)) =
          f (FundamentalGroup.fromPath (pmk (rep ⟨a,ha⟩))) := by
        apply congrArg FundamentalGroup.fromPath
        change pmk (δ.map G.continuous) = pmk ((rep ⟨a,ha⟩).map F.continuous)
        exact Path.Homotopic.Quotient.eq.mpr hδ.symm
      _ = f a := congrArg f (hrep ⟨a,ha⟩)
  have hle : Subgroup.closure (g : Set (FundamentalGroup K x)) ≤ j.range.comap f :=
    (Subgroup.closure_le (j.range.comap f)).mpr hsubset
  let a := FundamentalGroup.fromPath (pmk p)
  have ha : a ∈ Subgroup.closure (g : Set (FundamentalGroup K x)) := by
    rw [hgen]
    exact Subgroup.mem_top _
  have hm : f a ∈ j.range := hle ha
  obtain ⟨v,hv⟩ := hm
  obtain ⟨δ,hδ⟩ := Quotient.exists_rep v.toPath
  have he : v = FundamentalGroup.fromPath (pmk δ) :=
    congrArg FundamentalGroup.fromPath hδ.symm
  rw [he] at hv
  refine ⟨δ, Path.Homotopic.Quotient.eq.mp ?_⟩
  exact congrArg FundamentalGroup.toPath hv.symm

/-- A single controlled crossing and all controlled loops at its initial
point suffice to control paths with those two endpoints. -/
theorem paths_to_side_of_loops_and_crossing {K S B : Set A} (hKB : K ⊆ B)
    {x y : K} (hx : x.val ∈ S) (hy : y.val ∈ S)
    (q : Path x y) (hq : SidePaths S K B hKB hx hy q)
    (hloops : ∀ p : Path x x, SidePaths S K B hKB hx hx p)
    (p : Path x y) : SidePaths S K B hKB hx hy p := by
  obtain ⟨v,hv⟩ := hq
  obtain ⟨u,hu⟩ := hloops (p.trans q.symm)
  let F := subMap hKB
  let G := subMap (inter_subset_right : S ∩ B ⊆ B)
  refine ⟨u.trans v, Path.Homotopic.Quotient.eq.mp ?_⟩
  have h₁ : pmk (p.map F.continuous) =
      (pmk ((p.trans q.symm).map F.continuous)).trans (pmk (q.map F.continuous)) := by
    rw [path_map_trans_eq, path_map_symm_eq]
    simp only [pmk, mk_trans, mk_symm, trans_assoc, symm_trans, trans_refl]
  change pmk (p.map F.continuous) = pmk ((u.trans v).map G.continuous)
  have h₂ : pmk ((p.trans q.symm).map F.continuous) = pmk (u.map G.continuous) :=
    Path.Homotopic.Quotient.eq.mpr hu
  have h₃ : pmk (q.map F.continuous) = pmk (v.map G.continuous) :=
    Path.Homotopic.Quotient.eq.mpr hv
  rw [h₁,h₂,h₃,path_map_trans_eq] <;> rfl

/-- Evaluation of the finite relative tests for fixed endpoints in a
connected component. The ambient relative path theorem is used only for the
selected crossing and the finite generator representatives. -/
theorem uniform_fixed_endpoints {K S : Set A} {B : ℕ → Set A}
    (hMono : Monotone B)
    (hCatch : ∀ C : Set A, IsCompact C → ∃ b, C ⊆ B b)
    {b₀ : ℕ} (hK : K ⊆ B b₀) {x y : K}
    (hx : x.val ∈ S) (hy : y.val ∈ S) (q : Path x y)
    (hRel : ∀ {a b : K}, ∀ (ha : a.val ∈ S) (hb : b.val ∈ S) (p : Path a b),
      ∃ δ : Path (⟨a.val,ha⟩ : S) ⟨b.val,hb⟩,
        (p.map continuous_subtype_val).Homotopic (δ.map continuous_subtype_val))
    (g : Finset (FundamentalGroup K x))
    (hgen : Subgroup.closure (g : Set (FundamentalGroup K x)) = ⊤) :
    ∃ b, ∃ hb : b₀ ≤ b, ∀ p : Path x y, SidePaths S K (B b) (hK.trans (hMono hb)) hx hy p := by
  classical
  have hr (a : g) : ∃ p : Path x x, FundamentalGroup.fromPath (pmk p) = a.val := by
    obtain ⟨p,hp⟩ := Quotient.exists_rep a.val.toPath
    exact ⟨p,congrArg FundamentalGroup.fromPath hp⟩
  choose rep hrep using hr
  obtain ⟨δ₀,⟨H₀⟩⟩ := hRel hx hy q
  have hh (a : g) : ∃ δ : Path (⟨x.val,hx⟩ : S) ⟨x.val,hx⟩,
      Nonempty (((rep a).map continuous_subtype_val).Homotopy (δ.map continuous_subtype_val)) :=
    hRel hx hx (rep a)
  choose δ hδ using hh
  let H (a : g) := (hδ a).some
  obtain ⟨b₁,h₁⟩ := hCatch _ (isCompact_range H₀.continuous)
  have hN (a : g) : ∃ b, range (H a) ⊆ B b :=
    hCatch _ (isCompact_range (H a).continuous)
  choose j hj using hN
  let b := max b₀ (max b₁ (Finset.univ.sup j))
  have hb : b₀ ≤ b := le_max_left _ _
  have hb₁ : b₁ ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hbA (a : g) : j a ≤ b := (Finset.le_sup (f := j) (Finset.mem_univ a)).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  let hKB : K ⊆ B b := hK.trans (hMono hb)
  have hQ : SidePaths S K (B b) hKB hx hy q :=
    confined_side_path hKB q δ₀ H₀ (fun z => hMono hb₁ (h₁ (mem_range_self z)))
  have hG (a : g) : SidePaths S K (B b) hKB hx hx (rep a) :=
    confined_side_path hKB (rep a) (δ a) (H a)
      (fun z => hMono (hbA a) (hj a (mem_range_self z)))
  exact ⟨b,hb,paths_to_side_of_loops_and_crossing hKB hx hy q hQ
    (generated_loops_to_side hKB hx g hgen rep hrep hG)⟩

end Poincare4D.H1.Handle.I4S
