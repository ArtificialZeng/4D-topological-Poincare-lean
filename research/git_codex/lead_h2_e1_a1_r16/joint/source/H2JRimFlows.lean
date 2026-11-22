import H2LRimModel
import H2JProfile

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology

namespace Poincare4D.H2J
open H2L

section Rim
variable {A : Type} [TopologicalSpace A]

/-- One complete coordinate flow and its exact depth read. Two such
flows can implement the rim shears without a commutation hypothesis. -/
structure AxisFlow (d : A → ℝ × ℝ) (axis : ℝ × ℝ) where
  flow : C(ℝ × A,A)
  zero : ∀ x, flow (0,x) = x
  add : ∀ s t x, flow (s+t,x) = flow (s,flow (t,x))
  read : ∀ t x, d (flow (t,x)) = d x + t • axis

private def liftHeight (r : ℝ) (t : unitInterval) (p : ℝ × ℝ) : ℝ :=
  (t:ℝ)*rimRise r p.1*rimGate r p.2

private def turnHeight (r : ℝ) (t : unitInterval) (p : ℝ × ℝ) : ℝ :=
  2*(t:ℝ)*rimRise r (-p.2)*rimGate r p.1

variable {d : A → ℝ × ℝ} (V : AxisFlow d (0,1)) (H : AxisFlow d (1,0))

def rimFlowMove (r : ℝ) (q : unitInterval × A) : A :=
  let y := V.flow (liftHeight r q.1 (d q.2),q.2)
  H.flow (turnHeight r q.1 (d y),y)

theorem rimFlowMove_continuous (r : ℝ) (hd : Continuous d) : Continuous (rimFlowMove V H r) := by
  have hV := V.flow.continuous
  have hH := H.flow.continuous
  unfold rimFlowMove liftHeight turnHeight rimRise rimGate
  fun_prop

@[simp] theorem rimFlowMove_start (r : ℝ) (x : A) : rimFlowMove V H r (0,x) = x := by
  simp [rimFlowMove,liftHeight,turnHeight,V.zero,H.zero]

private theorem lift_read (r : ℝ) (t : unitInterval) (x : A) :
    d (V.flow (liftHeight r t (d x),x)) = rimVertical r (t,d x) := by
  rw [V.read]
  apply Prod.ext <;> simp [rimVertical,liftHeight]

private theorem turn_read (r : ℝ) (t : unitInterval) (x : A) :
    d (H.flow (turnHeight r t (d x),x)) = rimHorizontal r (t,d x) := by
  rw [H.read]
  apply Prod.ext <;> simp [rimHorizontal,turnHeight]

theorem rimFlowMove_read (r : ℝ) (t : unitInterval) (x : A) :
    d (rimFlowMove V H r (t,x)) = slabRimPush r (t,d x) := by
  unfold rimFlowMove slabRimPush
  rw [turn_read H,lift_read V]

private theorem cancel_flow {u : ℝ × ℝ} (F : AxisFlow d u) (s : ℝ) :
    Injective (fun x => F.flow (s,x)) := by
  intro x y he
  have h := congrArg (fun q => F.flow (-s,q)) he
  simpa only [← F.add,neg_add_cancel,F.zero] using h

theorem rimFlowMove_injective {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    Injective (fun x => rimFlowMove V H r (t,x)) := by
  intro x y h
  have hcoord : slabRimPush r (t,d x) = slabRimPush r (t,d y) := by
    have he := congrArg d h
    rw [rimFlowMove_read V H, rimFlowMove_read V H] at he
    exact he
  have hd := slabRimPush_injective hr t hcoord
  have hz : d (V.flow (liftHeight r t (d x),x)) = d (V.flow (liftHeight r t (d y),y)) := by
    rw [lift_read V,lift_read V,hd]
  change H.flow (turnHeight r t (d (V.flow (liftHeight r t (d x),x))),V.flow (liftHeight r t (d x),x)) =
    H.flow (turnHeight r t (d (V.flow (liftHeight r t (d y),y))),V.flow (liftHeight r t (d y),y)) at h
  rw [hz] at h
  have hm := cancel_flow H _ h
  rw [hd] at hm
  exact cancel_flow V _ hm

theorem rimFlowMove_fixed_sector {r : ℝ} (hr : 0 < r) (t : unitInterval) {x : A}
    (hx : 0 ≤ (d x).1) (hy : (d x).2 ≤ 0) : rimFlowMove V H r (t,x) = x := by
  have h₁ := rimRise_pos_coord hr.le hx
  have h₂ := rimRise_pos_coord hr.le (neg_nonneg.2 hy)
  simp [rimFlowMove,liftHeight,turnHeight,h₁,h₂,V.zero,H.zero]

private theorem rimFlowMove_depth_preimage (r : ℝ) {p : ℝ × ℝ} {y : A}
    (hp : slabRimPush r (1,p) = d y) : ∃ x, rimFlowMove V H r (1,x) = y ∧ d x = p := by
  let a := liftHeight r 1 p
  let q := rimVertical r (1,p)
  let b := turnHeight r 1 q
  let z := H.flow (-b,y)
  let x := V.flow (-a,z)
  have hq : d z = q := by
    change d (H.flow (-b,y)) = q
    rw [H.read,← hp]
    apply Prod.ext <;> simp [slabRimPush,rimHorizontal,b,turnHeight,q]
  have hx : d x = p := by
    change d (V.flow (-a,z)) = p
    rw [V.read,hq]
    apply Prod.ext <;> simp [a,q,rimVertical,liftHeight]
  refine ⟨x,?_,hx⟩
  unfold rimFlowMove
  rw [hx]
  have he : V.flow (liftHeight r 1 p,x) = z := by
    change V.flow (a,V.flow (-a,z)) = z
    rw [← V.add,add_neg_cancel,V.zero]
  rw [he]
  change H.flow (turnHeight r 1 (d z),z) = y
  rw [hq]
  change H.flow (b,H.flow (-b,y)) = y
  rw [← H.add,add_neg_cancel,H.zero]

/-- Exact rim image in coordinates for the two native or model flows.
Its interpretation on an actual rim needs the two global smooth depths. -/
theorem rimFlowMove_image {r : ℝ} (hr : 0 < r) :
    ((fun x => rimFlowMove V H r (1,x)) '' (d ⁻¹' rimBefore)) ∩ d ⁻¹' rimSquare r =
      d ⁻¹' (rimAfter ∩ rimSquare r) := by
  ext y
  constructor
  · rintro ⟨⟨x,hx,hxy⟩,hs⟩
    have h : d y ∈ ((fun p => slabRimPush r (1,p)) '' rimBefore) ∩ rimSquare r :=
      ⟨⟨d x,hx,(rimFlowMove_read V H r 1 x).symm.trans (congrArg d hxy)⟩,hs⟩
    rwa [slabRimPush_local_image hr] at h
  · rintro ⟨hy,hs⟩
    have h : d y ∈ ((fun p => slabRimPush r (1,p)) '' rimBefore) ∩ rimSquare r := by
      rw [slabRimPush_local_image hr]
      exact ⟨hy,hs⟩
    obtain ⟨⟨p,hp,hpd⟩,_⟩ := h
    obtain ⟨x,he,hd⟩ := rimFlowMove_depth_preimage V H r hpd
    have hxp : d x ∈ rimBefore := hd.symm ▸ hp
    exact ⟨⟨x,hxp,he⟩,hs⟩

/-- Explicit planar inhabitant of both calibrated axis flows. -/
def planarAxis (u : ℝ × ℝ) : AxisFlow (id : ℝ × ℝ → ℝ × ℝ) u where
  flow := ⟨fun z => z.2+z.1 • u,continuous_snd.add (continuous_fst.smul continuous_const)⟩
  zero := by intro x; simp
  add := by intro s t x; change x+(s+t) • u = (x+t • u)+s • u; rw [add_smul]; abel
  read := by intros; rfl

end Rim
end Poincare4D.H2J
