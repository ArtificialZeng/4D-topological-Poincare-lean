import H3XTwoHitReference

/-! The four-handle count model with literal connected, isolevel geometry
for the B sheets. The count labels do not supply actual towers or an H2 frame. -/
noncomputable section
set_option autoImplicit false
open Function Set Topology
namespace Poincare4D.H3X

namespace ConnectedActiveReference

def B2 : ℕ → ℕ | 1 => 1 | _ => 0
def B3 : ℕ → ℕ | 1 => 1 | _ => 0
def X2 (_ : ℕ) : ℕ := 0
def X3 : ℕ → ℕ | 0 => 1 | 1 => 1 | _ => 0
def BT : ℕ → ℕ | 1 => 1 | _ => 0

abbrev Ambient := ℝ × PairPoint

def level (h : ℝ) : Set Ambient := {p | p.1 = h}

theorem level_pathConnected (h : ℝ) : IsPathConnected (level h) := by
  let f : PairPoint → Ambient := fun x => (h,x)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  have he : f '' univ = level h := by
    ext p
    constructor
    · rintro ⟨x, _, rfl⟩
      rfl
    · intro hp
      refine ⟨p.2, trivial, Prod.ext ?_ rfl⟩
      exact hp.symm
  rw [← he]
  exact isPathConnected_univ.image hf

def slabHeight (i : Fin 6) : ℝ := i.val

theorem slabHeight_injective : Injective slabHeight := by
  intro i j h
  apply Fin.ext
  exact Nat.cast_injective (R := ℝ) h

theorem active_counts :
    0 < BT 1 ∧
    (B2 0 + B3 0 + X2 0 + X3 0) + (B2 1 + B3 1 + X2 1 + X3 1) = 4 ∧
    (∀ i, X3 i = X2 i + B2 i + B3 (i+1)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro i
  rcases i with _ | _ | i <;> rfl

def translate (t : ℝ) (p : Ambient) : Ambient := (p.1+t,p.2)

theorem translate_level (h t : ℝ) (p : level h) : translate t p ∈ level (h+t) := by
  change p.val.1 + t = h + t
  exact congrArg (· + t) p.property

def bDescending : Set Ambient := (fun x : PairPoint => ((0 : ℝ),x)) '' roundDescending
def bAscending : Set Ambient := (fun x : PairPoint => ((0 : ℝ),x)) '' roundAscending

theorem b_hits_in_connected_middle (s : Bool) :
    (0,roundHit s) ∈ bDescending ∩ bAscending ∩ level 0 :=
  ⟨⟨mem_image_of_mem _ (round_hits_mem s).1, mem_image_of_mem _ (round_hits_mem s).2⟩, rfl⟩

theorem b_hit_equiv : Nonempty ((Fin (BT 1) × Bool) ≃ ↥(bDescending ∩ bAscending)) := by
  obtain ⟨e⟩ := round_hit_coverage
  refine ⟨e.trans ?_⟩
  refine
    { toFun := fun p => ⟨(0,p.val), ⟨mem_image_of_mem _ p.property.1,
      mem_image_of_mem _ p.property.2⟩⟩
      invFun := fun p => ⟨p.val.2, ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun p => ?_ }
  · obtain ⟨⟨x,hx,he⟩,⟨y,hy,hf⟩⟩ := p.property
    exact ⟨congrArg Prod.snd he ▸ hx, congrArg Prod.snd hf ▸ hy⟩
  · obtain ⟨x,_,he⟩ := p.property.1
    apply Subtype.ext
    change ((0 : ℝ),p.val.2) = p.val
    have hfst := congrArg (fun q : Ambient => q.1) he
    exact Prod.ext hfst rfl

theorem connected_minActive4 :
    5 ≤ 6 ∧ 0 < BT 1 ∧
    (B2 0 + B3 0 + X2 0 + X3 0) + (B2 1 + B3 1 + X2 1 + X3 1) = 4 ∧
    (∀ i, X3 i = X2 i + B2 i + B3 (i+1)) ∧
    Injective slabHeight ∧ (∀ j, IsPathConnected (level (slabHeight j))) ∧
    IsPathConnected (level 0) ∧
    Nonempty ((Fin (BT 1) × Bool) ≃ ↥(bDescending ∩ bAscending)) ∧
    (0,roundHit true) ≠ ((0 : ℝ),roundHit false) ∧
    0 < roundNormalDet true ∧ roundNormalDet false < 0 :=
  ⟨by decide, active_counts.1, active_counts.2.1, active_counts.2.2,
    slabHeight_injective, fun j => level_pathConnected _, level_pathConnected 0,
    b_hit_equiv, fun h => round_two_hits_distinct (congrArg Prod.snd h),
    round_hits_opposite_orientation⟩

#print axioms level_pathConnected
#print axioms slabHeight_injective
#print axioms translate_level
#print axioms b_hits_in_connected_middle
#print axioms connected_minActive4
end ConnectedActiveReference
end Poincare4D.H3X
