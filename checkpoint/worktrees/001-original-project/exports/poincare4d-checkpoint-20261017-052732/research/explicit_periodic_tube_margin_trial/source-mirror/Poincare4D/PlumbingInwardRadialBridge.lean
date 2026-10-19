import Poincare4D.GlobalPlumbingInwardHeight
import Poincare4D.LocalPlumbingInwardCollar

/-! Actual radial normalization of the local and outside plumbing pieces.
Both inverse identities concern the original actual homotopy. The two
normalizations agree on the actual signed solid ports. -/

noncomputable section

namespace Poincare4D.PlumbingInwardRadialBridge

open Set Metric Topology ContinuousMap unitInterval
open GlobalSelfPlumbing GlobalPlumbingInwardHeight
open LocalPlumbingInwardCollar

theorem localImage_iff_height_pos (negative : Bool) (p : LocalPatch negative) :
    p ∈ localImage negative ↔ 0 < localHeight negative p := by
  constructor
  · intro hp
    exact div_pos (lt_min hp.1 hp.2.1) (by norm_num [normalRadius])
  · intro hp
    apply (localImage_iff_nonzero negative p).mpr
    by_contra h
    have hz : p ∈ GlobalPlumbingCore.localAxes negative := by
      change _ = 0 ∨ _ = 0
      exact Classical.not_not.mp (fun hn => h (not_or.mp hn))
    have hh := (localHeight_eq_zero_iff negative p).mpr hz
    linarith

def normalizeLocal (negative : Bool) (p : localImage negative) : LocalPatch negative :=
  localCollar negative (initialSource (localInverse negative p))

theorem continuous_normalizeLocal (negative : Bool) : Continuous (normalizeLocal negative) :=
  (continuous_localCollar negative).comp
    ((continuous_const.prodMk continuous_snd).comp (localCollarHomeomorph negative).symm.continuous)

def localTime (negative : Bool) (p : localImage negative) : Time := (localInverse negative p).1

theorem localTime_eq_inverseTime (negative : Bool) (p : localImage negative) :
    (localTime negative p:ℝ) = GlobalPlumbingInwardHeight.inverseTime negative
      (localInclusion negative p) := rfl

theorem normalizeLocal_height (negative : Bool) (p : localImage negative) :
    localHeight negative (normalizeLocal negative p) = 1 := by
  unfold normalizeLocal localHeight
  rw [realization_localCollar,norm_collarMap_first,norm_collarMap_second,
    min_radius (initialSource (localInverse negative p)).1.2.1]
  simp [initialSource,zeroTime,lowerRadius,normalRadius]

theorem normalizeLocal_mem_image (negative : Bool) (p : localImage negative) :
    normalizeLocal negative p ∈ localImage negative :=
  (localImage_iff_height_pos negative _).mpr (by rw [normalizeLocal_height]; norm_num)

/-- The original local homotopy actually recovers every point from its
computed time and its actual normalized boundary point. -/
theorem local_homotopy_recover (negative : Bool) (p : localImage negative) :
    GlobalPlumbingRetraction.localHomotopy negative
      (timeToInterval (localTime negative p),normalizeLocal negative p) = (p:LocalPatch negative) :=
  (localCollar_eq_localHomotopy negative (localInverse negative p)).symm.trans
    (localCollar_localInverse negative p)

theorem normalizeLocal_collar (negative : Bool) (p : Source normalRadius) :
    normalizeLocal negative (localCollarHomeomorph negative p) = localCollar negative (initialSource p) := by
  unfold normalizeLocal
  change localCollar negative (initialSource ((localCollarHomeomorph negative).symm
    (localCollarHomeomorph negative p))) = _
  rw [Homeomorph.symm_apply_apply]

theorem normalizeLocal_eq_self (negative : Bool) (p : localImage negative)
    (hp : localHeight negative p = 1) : normalizeLocal negative p = (p:LocalPatch negative) := by
  have ht : (localTime negative p:ℝ) = 0 := by
    rw [localTime_eq_inverseTime]
    change 1-localHeight negative p = 0
    rw [hp]
    ring
  have he : initialSource (localInverse negative p) = localInverse negative p :=
    Prod.ext (Subtype.ext ht.symm) rfl
  rw [normalizeLocal,he,localCollar_localInverse]

theorem local_homotopy_mem_image (negative : Bool) (t : Time) (p : LocalPatch negative)
    (hp : localHeight negative p = 1) :
    GlobalPlumbingRetraction.localHomotopy negative (timeToInterval t,p) ∈ localImage negative := by
  apply (localImage_iff_height_pos negative _).mpr
  rw [localHeight_homotopy,hp,mul_one]
  exact sub_pos.mpr t.2.2

/-- Normalization of every flowed actual unit-height boundary point recovers
that boundary point, retaining all radial and angular coordinates. -/
theorem normalizeLocal_homotopy (negative : Bool) (t : Time) (p : LocalPatch negative)
    (hp : localHeight negative p = 1)
    (himage : GlobalPlumbingRetraction.localHomotopy negative (timeToInterval t,p) ∈ localImage negative) :
    normalizeLocal negative ⟨GlobalPlumbingRetraction.localHomotopy negative (timeToInterval t,p),himage⟩ = p := by
  let p₀ : localImage negative := ⟨p,(localImage_iff_height_pos negative p).mpr (by rw [hp]; norm_num)⟩
  let q : Source normalRadius := (t,(localInverse negative p₀).2)
  have he : GlobalPlumbingRetraction.localHomotopy negative (timeToInterval t,p) = localCollar negative q := by
    have hh := localCollar_eq_localHomotopy negative q
    change localCollar negative q = GlobalPlumbingRetraction.localHomotopy negative
      (timeToInterval t,normalizeLocal negative p₀) at hh
    rw [normalizeLocal_eq_self negative p₀ hp] at hh
    exact hh.symm
  have hs : (⟨GlobalPlumbingRetraction.localHomotopy negative (timeToInterval t,p),himage⟩ :
      localImage negative) = localCollarHomeomorph negative q := Subtype.ext he
  rw [hs,normalizeLocal_collar]
  exact normalizeLocal_eq_self negative p₀ hp

def outsideImage : Set Outside := {p | (p.2:Plane) ≠ 0}

theorem isOpen_outsideImage : IsOpen outsideImage :=
  isOpen_ne_fun (continuous_subtype_val.comp continuous_snd) continuous_const

def normalizeNormal (w : closedBall (0:Plane) normalRadius) (hw : (w:Plane) ≠ 0) :
    closedBall (0:Plane) normalRadius :=
  ⟨(normalRadius/‖(w:Plane)‖) • (w:Plane),mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num [normalRadius]) (norm_pos_iff.mpr hw))]
    exact (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)).le)⟩

theorem normalizeNormal_norm (w : closedBall (0:Plane) normalRadius) (hw : (w:Plane) ≠ 0) :
    ‖(normalizeNormal w hw:Plane)‖ = normalRadius := by
  change ‖(normalRadius/‖(w:Plane)‖) • (w:Plane)‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num [normalRadius]) (norm_pos_iff.mpr hw))]
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)

def normalizeOutside (p : outsideImage) : Outside := (p.1.1,normalizeNormal p.1.2 p.2)

theorem continuous_normalizeOutside : Continuous normalizeOutside := by
  have hw : Continuous (fun p : outsideImage => (p.1.2:Plane)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  exact (continuous_fst.comp continuous_subtype_val).prodMk
    (((continuous_const.div hw.norm (fun p => norm_ne_zero_iff.mpr p.2)).smul hw).subtype_mk _)

theorem normalizeOutside_height (p : outsideImage) : outsideHeight (normalizeOutside p) = 1 := by
  change ‖(normalizeNormal p.1.2 p.2:Plane)‖/normalRadius = 1
  exact (congrArg (fun x : ℝ => x/normalRadius) (normalizeNormal_norm p.1.2 p.2)).trans
    (div_self (by norm_num [normalRadius]))

theorem outsideHeight_pos (p : outsideImage) : 0 < outsideHeight p :=
  div_pos (norm_pos_iff.mpr p.2) (by norm_num [normalRadius])

def outsideTime (p : outsideImage) : Time :=
  ⟨1-outsideHeight p,sub_nonneg.mpr (height_le_one false (outsideInclusion false p)),
    sub_lt_self 1 (outsideHeight_pos p)⟩

theorem outsideTime_eq_inverseTime (negative : Bool) (p : outsideImage) :
    (outsideTime p:ℝ) = GlobalPlumbingInwardHeight.inverseTime negative (outsideInclusion negative p) := rfl

theorem outside_homotopy_recover (p : outsideImage) :
    GlobalPlumbingRetraction.outsideHomotopy (timeToInterval (outsideTime p),normalizeOutside p) = (p:Outside) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1-(1-‖(p.1.2:Plane)‖/normalRadius)) •
      ((normalRadius/‖(p.1.2:Plane)‖) • (p.1.2:Plane)) = (p.1.2:Plane)
    rw [smul_smul]
    have hn := norm_ne_zero_iff.mpr p.2
    have hc : (1-(1-‖(p.1.2:Plane)‖/normalRadius))*(normalRadius/‖(p.1.2:Plane)‖) = 1 := by
      field_simp
      ring
    rw [hc,one_smul]

theorem outside_homotopy_mem_image (t : Time) (p : Outside) (hp : outsideHeight p = 1) :
    GlobalPlumbingRetraction.outsideHomotopy (timeToInterval t,p) ∈ outsideImage := by
  intro h
  have hh := outsideHeight_homotopy (timeToInterval t) p
  have hz := (outsideHeight_eq_zero_iff _).mpr h
  rw [hp,mul_one] at hh
  have ht := t.2.2
  change outsideHeight _ = 1-(t:ℝ) at hh
  linarith

theorem normalizeOutside_homotopy (t : Time) (p : Outside) (hp : outsideHeight p = 1)
    (himage : GlobalPlumbingRetraction.outsideHomotopy (timeToInterval t,p) ∈ outsideImage) :
    normalizeOutside ⟨GlobalPlumbingRetraction.outsideHomotopy (timeToInterval t,p),himage⟩ = p := by
  have hn : ‖(p.2:Plane)‖ = normalRadius := (div_eq_one_iff_eq (by norm_num [normalRadius])).mp hp
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (normalRadius/‖(1-(t:ℝ)) • (p.2:Plane)‖) • ((1-(t:ℝ)) • (p.2:Plane)) = (p.2:Plane)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.2.2.le),hn,smul_smul]
    have ht : 1-(t:ℝ) ≠ 0 := (sub_pos.mpr t.2.2).ne'
    have hc : normalRadius/((1-(t:ℝ))*normalRadius)*(1-(t:ℝ)) = 1 := by
      field_simp
    rw [hc,one_smul]

@[simp] theorem normalizeOutside_base (p : outsideImage) : (normalizeOutside p).1 = p.1.1 := rfl

theorem localPorts_mem_localImage_iff (negative : Bool) (a : Ports) :
    localPorts negative a ∈ localImage negative ↔ (a.2.2:Plane) ≠ 0 := by
  rw [localImage_iff_height_pos,localHeight_port]
  change 0 < ‖(a.2.2:Plane)‖/normalRadius ↔ (a.2.2:Plane) ≠ 0
  constructor
  · intro h hz
    rw [hz,norm_zero,zero_div] at h
    exact lt_irrefl 0 h
  · intro h
    exact div_pos (norm_pos_iff.mpr h) (by norm_num [normalRadius])

theorem outsidePorts_mem_outsideImage_iff (a : Ports) :
    outsidePorts a ∈ outsideImage ↔ (a.2.2:Plane) ≠ 0 := Iff.rfl

def normalizePorts (a : Ports) (ha : (a.2.2:Plane) ≠ 0) : Ports :=
  (a.1,(a.2.1,normalizeNormal a.2.2 ha))

theorem normalizeOutside_port (a : Ports) (ha : (a.2.2:Plane) ≠ 0) :
    normalizeOutside ⟨outsidePorts a,ha⟩ = outsidePorts (normalizePorts a ha) := rfl

theorem portContraction_recover (a : Ports) (ha : (a.2.2:Plane) ≠ 0) :
    ((normalizePorts a ha).1,GlobalPlumbingRetraction.portContraction
      (timeToInterval (outsideTime ⟨outsidePorts a,ha⟩)) (normalizePorts a ha).2) = a := by
  have hn := congrArg (fun p : Outside => p.2) (outside_homotopy_recover ⟨outsidePorts a,ha⟩)
  exact Prod.ext rfl (Prod.ext rfl hn)

theorem normalizePorts_localHeight (negative : Bool) (a : Ports) (ha : (a.2.2:Plane) ≠ 0) :
    localHeight negative (localPorts negative (normalizePorts a ha)) = 1 := by
  rw [localHeight_port]
  exact normalizeOutside_height ⟨outsidePorts a,ha⟩

theorem normalizeLocal_port (negative : Bool) (a : Ports) (ha : (a.2.2:Plane) ≠ 0)
    (hlocal : localPorts negative a ∈ localImage negative) :
    normalizeLocal negative ⟨localPorts negative a,hlocal⟩ = localPorts negative (normalizePorts a ha) := by
  let t := outsideTime ⟨outsidePorts a,ha⟩
  have he : GlobalPlumbingRetraction.localHomotopy negative
      (timeToInterval t,localPorts negative (normalizePorts a ha)) = localPorts negative a := by
    rw [GlobalPlumbingRetraction.localHomotopy_port,portContraction_recover]
  have hp := normalizePorts_localHeight negative a ha
  have hh := normalizeLocal_homotopy negative t (localPorts negative (normalizePorts a ha)) hp
    (by rw [he]; exact hlocal)
  simpa only [he] using hh

/-- Exact coherence on both actual signed ports, suitable for quotient
descent of the whole normalization map. -/
theorem normalize_port_coherence (negative : Bool) (a : Ports) (ha : (a.2.2:Plane) ≠ 0)
    (hlocal : localPorts negative a ∈ localImage negative) :
    localInclusion negative (normalizeLocal negative ⟨localPorts negative a,hlocal⟩) =
      outsideInclusion negative (normalizeOutside ⟨outsidePorts a,ha⟩) := by
  rw [normalizeLocal_port negative a ha hlocal,normalizeOutside_port]
  exact innerPort_coherence negative (normalizePorts a ha)

end Poincare4D.PlumbingInwardRadialBridge
