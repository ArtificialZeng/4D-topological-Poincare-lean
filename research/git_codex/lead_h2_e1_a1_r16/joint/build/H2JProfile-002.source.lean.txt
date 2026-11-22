import H2JStatements
import H2LChamferSupport

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open H2F H2L

section Profile
variable {A : Type} [TopologicalSpace A]

def profileBox (ε : ℝ) : Set (ℝ × ℝ) := {p | |p.1| < 2*ε ∧ |p.2| < 2*ε}

theorem profile_nonneg (ε : ℝ) (p : ℝ × ℝ) : 0 ≤ diagonalDisplacement ε p := le_max_left _ _

theorem profile_le {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ × ℝ) : diagonalDisplacement ε p ≤ ε/2 := by
  apply max_le (by linarith)
  linarith [cornerOffset_le hε (p.1-p.2),abs_nonneg (min p.1 p.2)]

theorem profile_zero_off_box {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ} (hp : p ∉ profileBox ε) :
    diagonalDisplacement ε p = 0 := by
  have hn : 2*ε ≤ |p.1| ∨ 2*ε ≤ |p.2| := by
    by_contra! h
    exact hp h
  have h := congrArg Prod.fst (diagonalChamferPush_fixed_ambient hε (1:unitInterval) p hn)
  change p.1 + ((1:unitInterval):ℝ)*diagonalDisplacement ε p = p.1 at h
  change p.1 + (1:ℝ)*diagonalDisplacement ε p = p.1 at h
  rw [one_mul] at h
  linarith

theorem profileBox_invariant {ε : ℝ} (hε : 0 < ε) (t : unitInterval) {p : ℝ × ℝ}
    (hp : p ∈ profileBox ε) : diagonalChamferPush ε (t,p) ∈ profileBox ε := by
  by_contra hq
  have hz := profile_zero_off_box hε hq
  have he : diagonalChamferPush ε (t,diagonalChamferPush ε (t,p)) = diagonalChamferPush ε (t,p) := by
    let q := diagonalChamferPush ε (t,p)
    change diagonalChamferPush ε (t,q) = q
    have hq0 : diagonalDisplacement ε q = 0 := hz
    apply Prod.ext <;> simp [diagonalChamferPush,hq0]
  have hpq := diagonalChamferPush_injective ε t he
  exact hq (hpq.symm ▸ hp)

/-- A flow on the ambient space, calibrated on the padded input range of
one ridge profile. The depth read is for bounded times in both directions. -/
structure CalibratedProfile (ε : ℝ) (d : A → ℝ × ℝ) where
  flow : ℝ × A → A
  zero : ∀ x, flow (0,x) = x
  add : ∀ s t (x : A), flow (s+t,x) = flow (s,flow (t,x))
  read : ∀ x, d x ∈ profileBox ε → ∀ t, |t| ≤ ε/2 →
    d (flow (t,x)) = ((d x).1+t,(d x).2+t)

namespace CalibratedProfile
variable {ε : ℝ} {d : A → ℝ × ℝ} (F : CalibratedProfile ε d)

def move (q : unitInterval × A) : A :=
  F.flow ((q.1:ℝ)*diagonalDisplacement ε (d q.2),q.2)

@[simp] theorem move_start (x : A) : F.move (0,x) = x := by simp [move,F.zero]

theorem move_fixed (t : unitInterval) {x : A} (h : diagonalDisplacement ε (d x) = 0) :
    F.move (t,x) = x := by simp [move,h,F.zero]

theorem move_read (hε : 0 < ε) (t : unitInterval) (x : A) :
    d (F.move (t,x)) = diagonalChamferPush ε (t,d x) := by
  by_cases hx : d x ∈ profileBox ε
  · apply F.read x hx
    have ht : 0 ≤ (t:ℝ)*diagonalDisplacement ε (d x) :=
      mul_nonneg t.property.1 (profile_nonneg ε (d x))
    rw [abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (profile_nonneg ε (d x)) t.property.2).trans (profile_le hε.le _)
  · have hz := profile_zero_off_box hε hx
    rw [F.move_fixed t hz]
    apply Prod.ext <;> simp [diagonalChamferPush,hz]

theorem move_injective (hε : 0 < ε) (t : unitInterval) : Injective (fun x => F.move (t,x)) := by
  intro x y h
  have hh : d (F.move (t,x)) = d (F.move (t,y)) := congrArg d h
  rw [F.move_read hε,F.move_read hε] at hh
  have hd : d x = d y := diagonalChamferPush_injective ε t hh
  let s := (t:ℝ)*diagonalDisplacement ε (d x)
  have hs : F.flow (s,x) = F.flow (s,y) := by
    change F.flow ((t:ℝ)*diagonalDisplacement ε (d x),x) =
      F.flow ((t:ℝ)*diagonalDisplacement ε (d y),y) at h
    rwa [← hd] at h
  have hy := congrArg (fun z => F.flow (-s,z)) hs
  simp only [← F.add,neg_add_cancel,F.zero] at hy
  exact hy

private theorem move_has_depth_preimage (hε : 0 < ε) {y : A} {p : ℝ × ℝ}
    (h : diagonalChamferPush ε (1,p) = d y) : ∃ x : A, F.move (1,x) = y ∧ d x = p := by
  by_cases hp : p ∈ profileBox ε
  · let s := diagonalDisplacement ε p
    let x := F.flow (-s,y)
    have hy : d y ∈ profileBox ε := h ▸ profileBox_invariant hε 1 hp
    have hs : |(-s)| ≤ ε/2 := by
      rw [abs_neg,abs_of_nonneg (profile_nonneg _ _)]
      exact profile_le hε.le p
    have hread := F.read y hy (-s) hs
    have hd : d x = p := by
      change d (F.flow (-s,y)) = p
      rw [hread,← h]
      apply Prod.ext <;> simp [diagonalChamferPush,s]
    refine ⟨x,?_,hd⟩
    change F.flow (((1:unitInterval):ℝ)*diagonalDisplacement ε (d x),F.flow (-s,y)) = y
    change F.flow ((1:ℝ)*diagonalDisplacement ε (d x),F.flow (-s,y)) = y
    rw [hd,one_mul]
    change F.flow (s,F.flow (-s,y)) = y
    rw [← F.add,add_neg_cancel,F.zero]
  · have hz := profile_zero_off_box hε hp
    have he : p = d y := (show diagonalChamferPush ε (1,p) = p from
      Prod.ext (by simp [diagonalChamferPush,hz]) (by simp [diagonalChamferPush,hz])).symm.trans h
    exact ⟨y,F.move_fixed 1 (he ▸ hz),he.symm⟩

/-- The exact image on a neighbourhood described by the two inequalities.
Both the interior and frontier use the same variable-time ambient map. -/
theorem image_local (hε : 0 < ε) {C G : Set A}
    (hG : ∀ x ∉ G, diagonalDisplacement ε (d x) = 0)
    (hC : ∀ x ∈ G, x ∈ C ↔ 0 ≤ (d x).1 ∧ 0 ≤ (d x).2) :
    ((fun x => F.move (1,x)) '' C) ∩ G = {x | 0 ≤ chamfer ε (d x)} ∩ G := by
  ext y
  constructor
  · rintro ⟨⟨x,hx,hxy⟩,hy⟩
    have hxG : x ∈ G := by
      by_contra hn
      exact hn ((F.move_fixed 1 (hG x hn)).symm.trans hxy ▸ hy)
    have hpre : d y ∈ ((fun p => diagonalChamferPush ε (1,p)) '' {p | 0 ≤ p.1 ∧ 0 ≤ p.2}) :=
      ⟨d x,(hC x hxG).1 hx,(F.move_read hε 1 x).symm.trans (congrArg d hxy)⟩
    rw [diagonalChamferPush_image] at hpre
    exact ⟨hpre,hy⟩
  · rintro ⟨hgood,hy⟩
    have hh : d y ∈ ((fun p => diagonalChamferPush ε (1,p)) '' {p | 0 ≤ p.1 ∧ 0 ≤ p.2}) := by
      rwa [diagonalChamferPush_image]
    obtain ⟨p,hp,he⟩ := hh
    obtain ⟨x,hxy,hd⟩ := F.move_has_depth_preimage hε he
    have hx : x ∈ G := by
      by_contra hn
      exact hn ((F.move_fixed 1 (hG x hn)).symm.trans hxy ▸ hy)
    exact ⟨⟨x,(hC x hx).2 (hd.symm ▸ hp),hxy⟩,hy⟩

/-- Joint continuity needs only `ContinuousOn` around the support and
small times. Outside that support the map is the identity. -/
theorem move_continuous (hε : 0 < ε) {G K : Set A} (hd : ContinuousOn d G)
    (hG : IsOpen G) (hK : IsClosed K) (hKG : K ⊆ G)
    (hflow : ContinuousOn F.flow (Icc (-ε/2) (ε/2) ×ˢ G))
    (hfix : ∀ x ∉ K, diagonalDisplacement ε (d x) = 0) : Continuous F.move := by
  let V : Set (unitInterval × A) := Prod.snd ⁻¹' G
  let J : Set (unitInterval × A) := Prod.snd ⁻¹' Kᶜ
  have hV : IsOpen V := hG.preimage continuous_snd
  have hJ : IsOpen J := hK.isOpen_compl.preimage continuous_snd
  have hu : V ∪ J = univ := eq_univ_of_forall fun z => by
    by_cases hz : z.2 ∈ G
    · exact Or.inl hz
    · exact Or.inr (fun h => hz (hKG h))
  rw [← continuousOn_univ,← hu,continuousOn_union_iff_of_isOpen hV hJ]
  constructor
  · have hdisp : Continuous (diagonalDisplacement ε) := continuous_const.max
      (((cornerOffset_continuous ε).comp (continuous_fst.sub continuous_snd)).sub
      (((continuous_fst.min continuous_snd).abs).div_const _))
    have hdp : ContinuousOn (fun z : unitInterval × A => d z.2) V :=
      hd.comp continuous_snd.continuousOn (fun _ h => h)
    have ht : ContinuousOn (fun z : unitInterval × A => (z.1:ℝ)*diagonalDisplacement ε (d z.2)) V :=
      (continuous_subtype_val.comp continuous_fst).continuousOn.mul (hdisp.comp_continuousOn hdp)
    apply hflow.comp (ht.prodMk continuous_snd.continuousOn)
    intro z hz
    have h0 := mul_nonneg z.1.property.1 (profile_nonneg ε (d z.2))
    exact ⟨⟨by linarith, (mul_le_of_le_one_left (profile_nonneg ε (d z.2)) z.1.property.2).trans
      (profile_le hε.le _)⟩,hz⟩
  · exact continuous_snd.continuousOn.congr (fun z hz => F.move_fixed z.1 (hfix z.2 hz))

end CalibratedProfile

/-- Concrete inhabitant of the profile API, with genuine moving vertices. -/
def planarProfile (ε : ℝ) : CalibratedProfile ε (id : ℝ × ℝ → ℝ × ℝ) where
  flow := fun (t,p) => (p.1+t,p.2+t)
  zero := fun _ => by simp
  add := fun _ _ _ => by apply Prod.ext <;> dsimp <;> ring
  read := fun _ _ _ _ => rfl

end Profile
end Poincare4D.H2J
