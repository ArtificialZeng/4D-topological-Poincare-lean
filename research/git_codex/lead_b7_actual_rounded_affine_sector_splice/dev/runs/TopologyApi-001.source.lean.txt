import B7FullRimPlacement
open Set Filter Topology Function Lean Elab Command
run_cmd do
  for (name, _) in (← getEnv).constants.toList do
    let a := name.toString
    if (a.contains "IsEmbedding" || a.contains "IsOpenEmbedding") &&
      (a.contains "ontinuousOn" || a.contains "nvFun" || a.contains "estrict" || a.contains "continuousAt") then
      logInfo m!"{name}"
#check IsEmbedding.subtypeVal
#check isOpenMap_iff_nhds_le
#check ContinuousOn.comp_continuous
#check ContinuousOn.subtype_mk
#check ContinuousOn.image
#check IsEmbedding.map_nhdsWithin_eq
#check Filter.Tendsto.congr'
#check Circle.norm_coe
