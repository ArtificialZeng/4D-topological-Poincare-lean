import IntegerFramingTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace unitInterval
open scoped Classical
namespace Poincare4D.ActualIntegerFramingObstruction
open DifferentialGeometry.Topology
local instance : Fact ((0 : ℝ)<1) := ⟨one_pos⟩

@[simp] theorem turns_I0 : (((0 : I) : ℝ) : Turns)=0 := by simp
@[simp] theorem turns_I1 : (((1 : I) : ℝ) : Turns)=0 := by simp

def turnLoopPath (g : C(Turns,Turns)) : Path (g 0) (g 0) where
  toFun t:=g ((t : ℝ) : Turns)
  continuous_toFun:=g.continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)
  source':=by rw [turns_I0]
  target':=by rw [turns_I1]

theorem pathToCircle_turnLoopPath (g : C(Turns,Turns)) : pathToCircle (turnLoopPath g)=g := by
  ext θ
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective θ
  rw [pathToCircle_coe]
  rfl

def initialTurn (g : C(Turns,Turns)) : ℝ := Classical.choose (QuotientAddGroup.mk_surjective (g 0))
theorem initialTurn_spec (g : C(Turns,Turns)) : ((initialTurn g : ℝ) : Turns)=g 0 :=
  Classical.choose_spec (QuotientAddGroup.mk_surjective (g 0))

/-- The real lift is supplied by the actual quotient covering, at its correct original base. -/
def turnLift (g : C(Turns,Turns)) : C(I,ℝ) :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath (turnLoopPath g) (initialTurn g)
    ((turnLoopPath g).source.trans (initialTurn_spec g).symm)

theorem turnLift_lifts (g : C(Turns,Turns)) (t : I) :
    ((turnLift g t : ℝ) : Turns)=g ((t : ℝ) : Turns) :=
  congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts
    (turnLoopPath g) (initialTurn g) ((turnLoopPath g).source.trans (initialTurn_spec g).symm)) t

theorem turnLift_zero (g : C(Turns,Turns)) : turnLift g 0=initialTurn g :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_zero _ _ _

/-- The endpoint difference is an INTEGER, by equality in the actual additive quotient. -/
theorem turnLift_integral (g : C(Turns,Turns)) : ∃ n : ℤ,turnLift g 1-turnLift g 0=(n : ℝ) := by
  have h10 : ((turnLift g 1 : ℝ) : Turns)=((turnLift g 0 : ℝ) : Turns) := by
    rw [turnLift_lifts,turnLift_lifts,turns_I1,turns_I0]
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h10)
  rw [zsmul_eq_mul,mul_one] at hk
  refine ⟨-k,?_⟩
  push_cast
  linarith

/-- Floor extracts the actual integral endpoint displacement, never a logical nullity test. -/
def turnWinding (g : C(Turns,Turns)) : ℤ := ⌊turnLift g 1-turnLift g 0⌋

theorem turnWinding_endpoint (g : C(Turns,Turns)) :
    turnLift g 1-turnLift g 0=(turnWinding g : ℝ) := by
  obtain ⟨n,hn⟩ := turnLift_integral g
  simp only [turnWinding,hn,Int.floor_intCast]

theorem turnWinding_eq_zero_iff (g : C(Turns,Turns)) :
    turnWinding g=0 ↔ turnLift g 1=turnLift g 0 := by
  constructor
  · intro hn
    have h:=turnWinding_endpoint g
    rw [hn,Int.cast_zero] at h
    linarith
  · intro hf
    simp [turnWinding,hf]

/-- Any real continuous lift of the SAME path has the same endpoint displacement.
This includes changing the initial additive lift constant. -/
theorem turnLift_independent (g : C(Turns,Turns)) (f : C(I,ℝ))
    (hf : ∀ t : I,((f t : ℝ) : Turns)=g ((t : ℝ) : Turns)) :
    f 1-f 0=turnLift g 1-turnLift g 0 := by
  let a := f 0-turnLift g 0
  have ha : ((a : ℝ) : Turns)=0 := by
    rw [AddCircle.coe_sub,hf,turnLift_lifts,sub_self]
  have he : ((↑) : ℝ→Turns) ∘ f=((↑) : ℝ→Turns) ∘ (fun t=>turnLift g t+a) := by
    funext t
    change ((f t : ℝ) : Turns)=((turnLift g t+a : ℝ) : Turns)
    rw [AddCircle.coe_add,ha,add_zero,hf,turnLift_lifts]
  have H := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq f.continuous
    ((turnLift g).continuous.add continuous_const) he (0 : I) (by dsimp [a]; ring)
  have H1:=congrFun H (1 : I)
  dsimp [a] at H1
  linarith

/-- Nullity is detected by closedness of the actual lift. Free-to-based transport
is handled by the existing pathToCircle theorem, not by assuming a fixed base. -/
theorem turnLoop_null_iff (g : C(Turns,Turns)) : g.Nullhomotopic ↔ turnWinding g=0 := by
  rw [turnWinding_eq_zero_iff]
  constructor
  · intro hg
    have hp : (turnLoopPath g).Homotopic (Path.refl (g 0)) := by
      apply (pathToCircle_nullhomotopic_iff _).mp
      rw [pathToCircle_turnLoopPath]
      exact hg
    have he := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_apply_one_eq_of_homotopicRel
      hp (initialTurn g) ((turnLoopPath g).source.trans (initialTurn_spec g).symm)
      (initialTurn_spec g).symm
    change turnLift g 1=(AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
      (ContinuousMap.const I (g 0)) (initialTurn g) (initialTurn_spec g).symm 1 at he
    rw [(AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_const] at he
    exact he.trans (turnLift_zero g).symm
  · intro hc
    let Γ : Path (turnLift g 0) (turnLift g 0) := {
      toFun:=turnLift g
      continuous_toFun:=(turnLift g).continuous
      source':=rfl
      target':=hc }
    let q : C(ℝ,Turns) := ⟨(↑), (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous⟩
    have hh : (q.comp Γ.toContinuousMap).HomotopicRel
        (q.comp (ContinuousMap.const I (turnLift g 0))) {0,1} :=
      (SimplyConnectedSpace.paths_homotopic Γ (Path.refl _)).map q
    have he0 : q.comp Γ.toContinuousMap=(turnLoopPath g).toContinuousMap := by
      ext t
      exact turnLift_lifts g t
    have he1 : q.comp (ContinuousMap.const I (turnLift g 0))=ContinuousMap.const I (g 0) := by
      ext t
      change ((turnLift g 0 : ℝ) : Turns)=g 0
      simpa only [turns_I0] using turnLift_lifts g (0 : I)
    rw [he0,he1] at hh
    rw [←pathToCircle_turnLoopPath g]
    exact (pathToCircle_nullhomotopic_iff _).mpr hh

end Poincare4D.ActualIntegerFramingObstruction
