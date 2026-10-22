from pathlib import Path
r=Path(__file__).resolve().parent.parent
h=(r/'environment/proof_header.txt').read_text()
b='''
/-- Actual tube reading on the actual open chart source. -/
theorem room_normal_value (room : NativeRoom A E W F N B)
    (x : ActualBoundaryTwistStrip.Four) (hx : x∈room.chart.source) :
    ambientNormal O T (room.chart x)=a.val+x 2 • E.edges.F.P.normal (x 0)+
      x 3 • normalQuarterTurn (E.edges.F.P.normal (x 0)) := by
  obtain ⟨_,z,hz,he⟩ := room.formula x hx
  rw [he]
  exact (ambientNormal_wholeTube O T (z,room.sphere.chart (x 0,x 1))).trans hz

/-- Differentiating the original tube formula where both normal coordinates vanish. -/
theorem room_normal_jet (room : NativeRoom A E W F N B)
    (x v : ActualBoundaryTwistStrip.Four) (hx : x∈room.chart.source)
    (hx2 : x 2=0) (hx3 : x 3=0) :
    mfderiv JFour 𝓘(ℝ,E2) (ambientNormal O T) (room.chart x)
      (mfderiv sourceModel JFour room.chart x v)=
      v 2 • E.edges.F.P.normal (x 0)+v 3 • normalQuarterTurn (E.edges.F.P.normal (x 0)) := by
  let n : ActualBoundaryTwistStrip.Four → E2 := fun y => E.edges.F.P.normal (y 0)
  let j : ActualBoundaryTwistStrip.Four → E2 := fun y => normalQuarterTurn (n y)
  have hn : DifferentiableAt ℝ n x :=
    (E.edges.F.P.normal_smooth.comp (contDiff_apply 0)).differentiable (by simp) x
  have hjc : ContDiff ℝ ∞ (normalQuarterTurn : E2→E2) := by
    unfold normalQuarterTurn
    fun_prop
  have hj : DifferentiableAt ℝ j x := hjc.differentiable (by simp) _ |>.comp x hn
  have hc (i : Fin 4) : HasFDerivAt (fun y : ActualBoundaryTwistStrip.Four => y i)
      (ContinuousLinearMap.proj i) x := (ContinuousLinearMap.proj i).hasFDerivAt
  have h2 := (hc 2).smul hn.hasFDerivAt
  have h3 := (hc 3).smul hj.hasFDerivAt
  have hf := ((hasFDerivAt_const x a.val).add h2).add h3
  have heq : (ambientNormal O T ∘ room.chart)=ᶠ[𝓝 x]
      (fun y => a.val+y 2 • n y+y 3 • j y) := by
    filter_upwards [room.chart.open_source.mem_nhds hx] with y hy
    exact room_normal_value room y hy
  have hder := (hf.congr_of_eventuallyEq heq.symm).fderiv
  have hchart := (room.smooth.contMDiffAt (room.chart.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hnormal := (ambientNormal_smoothAt O T (room.target_tube (room.chart.map_source hx))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp x hnormal hchart
  rw [mfderiv_eq_fderiv,hder] at hcomp
  have hv := (DFunLike.congr_fun hcomp v).symm
  simpa [hx2,hx3,n,j] using hv

end Poincare4D.ActualIntegerSignedCrossing
#print axioms Poincare4D.ActualIntegerSignedCrossing.room_normal_jet
'''
(r/'source/NativeNormalJet.lean').write_text(h+b)
