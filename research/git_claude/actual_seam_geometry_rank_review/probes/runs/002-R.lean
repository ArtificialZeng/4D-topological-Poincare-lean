import CorrectedSeamImmersionMain
/-! Bounded review probe (no receipt): closure facts for root's seam rank assembly 17de6e6a4. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let closure (r : Name) : Std.HashSet Name := Id.run do
    let mut s : Std.HashSet Name := {}
    let mut st : Array Name := #[r]
    while !st.isEmpty do
      let n := st.back!
      st := st.pop
      unless s.contains n do
        s := s.insert n
        match env.find? n with
        | some ci =>
          let vals : Array Expr := match ci with
            | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
          for e in vals.push ci.type do
            for m in e.getUsedConstants do
              unless s.contains m do st := st.push m
        | none => pure ()
    return s
  let rank := closure `Poincare4D.ActualCorrectedSeamImmersion.correctedSeamImmersionTarget_holds
  let both := closure `Poincare4D.ActualCorrectedSeamImmersion.original_corrected_seam_geometry_and_rank
  let geo := `Poincare4D.ActualCorrectedSeamSmoothPiecesProof.correctedSeamSmoothPiecesTarget_holds
  IO.println s!"RANK-CLOSURE\t{rank.size}\tBOTH-CLOSURE\t{both.size}"
  -- (4) non-circular: the rank producer uses NO constant of my geometry PROOF module
  let mut geoInRank := 0
  for n in rank.toList do
    if (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) == some `CorrectedSeamSmoothPieces then
      geoInRank := geoInRank + 1
  IO.println s!"RANK-USES-GEOMETRY-PROOF-MODULE\t{geoInRank}"
  IO.println s!"BOTH-USES-GEOMETRY-PRODUCER\t{both.contains geo}"
  for r in [`Poincare4D.ActualBoundaryPieceImmersion.boundaryPieceImmersionTarget_holds,
      `Poincare4D.ActualOutsideStripImmersion.outsideStripImmersionTarget_holds,
      `Poincare4D.ActualCorrectedMarkSmoothLiftProof.lift_neg_lift,
      `Poincare4D.ActualCorrectedMarkSmoothLiftProof.contDiff_lift,
      `Poincare4D.FiniteKinkPorts.outerRadius_pos,
      `Poincare4D.ExplicitFiniteGeneratorTubes.radius_pos,
      `Poincare4D.ExplicitFiniteGeneratorTubes.radius_lt_width,
      `Poincare4D.BoundaryPeriodicLocal.left_lt_right,
      `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.piece,
      `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.physicalMap,
      `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.firstHalf,
      `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.outsideF,
      `Poincare4D.ActualCorrectedMarkSmoothLiftNext.physical, `sorryAx] do
    IO.println s!"RANK-USES\t{r}\t{rank.contains r}"
  -- (4) literally the same frozen objects in both conjuncts' statement types
  let tyConsts (n : Name) : Array Name := match env.find? n with
    | some ci => ci.type.getUsedConstants | none => #[]
  for d in [`Poincare4D.ActualCorrectedSeamImmersion.correctedSeamImmersionTarget,
      `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.correctedSeamSmoothPiecesTarget] do
    let v := match env.find? d with | some (.defnInfo v) => v.value.getUsedConstants | _ => #[]
    let shared := v.filter fun c => [`Poincare4D.ActualCorrectedSeamSmoothPiecesNext.piece,
      `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.physicalMap,
      `Poincare4D.ActualCorrectedMarkSmoothLiftNext.physical].contains c
    IO.println s!"TARGET-BODY\t{d}\t{shared}\tmodule\t{(env.getModuleIdxFor? d).map fun i => env.header.moduleNames[i.toNat]!}"
  let _ := tyConsts
  -- no success/certificate-named constant inside the rank target body
  match env.find? `Poincare4D.ActualCorrectedSeamImmersion.correctedSeamImmersionTarget with
  | some (.defnInfo v) =>
    let bad := v.value.getUsedConstants.filter fun c =>
      (c.toString.splitOn "Success").length > 1 || (c.toString.splitOn "Certificate").length > 1
    IO.println s!"RANK-TARGET-SUCCESS-NAMES\t{bad}"
  | _ => pure ()
#print axioms Poincare4D.ActualCorrectedSeamImmersion.original_corrected_seam_geometry_and_rank
