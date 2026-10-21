# Necessary consumer correction — native BAND-aware radius cutoff

Root accepts Codex lowering consumer's exact countercheck: original global P0={r≠q},P1={q} orbit-exclusion cannot be supplied from same-index allPairs, because outside-band indexzero p must remain connected to q through the intended goodPair basin. This is a ROOT CONTRACT mistake, not author failure or a new open mathematical problem. Preserve all work on the global cutoff/radius producer; its proof is largely reusable. Do NOT try to exclude the necessary index0/1 orbit.

PRIMARY task is now the faithful native version of reference Cancellation/Setup/Isolate.lean exists_trajectoryCutoff' lines554–~845, not the global variant. Same exclusive native_cutoff_radius directory, same actual original D/F (do not restrict to a new fake manifold, no Boundaryless). Keep your design freedom and existing proofs; root will accept actual band version, not pretend global result closes lowering.

Full exact band hypotheses match the reference, replacing M→literalW,I→fiveModel,f→g,D.flow→actualF.flow, and add native hint for all actual chart neighborhoods. Inputs hf,D,F,{a₂ b₂},ha₂:a≤a₂,hb₂:b₂≤b,P0/P1,
hP:∀p∈crit,g p∈Ioo a₂ b₂→p∈P0∨p∈P1; hdisj asbefore;
c∈Ioo a₂ b₂,epsilon>0; global r0²<2epsilon and8epsilon<rm²;
hsep:∀p∈crit,g p∉Ioo a₂ b₂→g p+epsilon≤a₂ ∨ b₂≤g p-epsilon;
hcε:∀p∈crit,g p∈Ioo a₂ b₂→(g p<c→g p+epsilon<c)∧(c<g p→c<g p-epsilon);
hcne:∀p∈crit,g p∈Ioo a₂ b₂→g p≠c;
r' and r0<r';
hnocommon:∀p hp q hq,p∈P0→q∈P1→g p∈Ioo a₂ b₂→g q∈Ioo a₂ b₂→∀x∈chi_p''{morseNorm5<r'p},∀t,F.flow t x∉chi_q''{morseNorm5<r'q}.

OUTPUT exists μ,ρ, original all-critical radius-room r0<ρ≤r',ρ²≤2epsilon; ContMDiffOn fiveModel Iℝℝ∞ μ (g⁻¹'Ioo a₂ b₂),bounds0≤μ≤1, actual derivativealongD.V=0 ON THAT BAND; μ=0/1 on corresponding actual modelρballs ONLY for the criticalpoints whose gvalue lies IN THAT BAND; and native boundary eventualμ=0 for boundarypoints with g in THAT BAND. Stronger throughBall constness onlyforin-bandcrit if convenient. No globalorbitexclusion outsideband. Suggested name exists_native_band_trajectoryCutoff_with_radius, namespace CutoffRadius (tell root actualfullname).

Reference proof has crucial filtered K0/K1 and covers outside-band critical cases using hsep; port its full case analysis with your existing native helpers. Add actual physicalboundary to closed zero set as native global proof already does; native hint/thick_subset_interior gives disjointness with K1, so eventual boundaryzero remains real. Root's other author is independently proving arbitrary-finite-crit single-target rearrangement-shape/OriginalMorseData consumer using this exact band μ, not producing your cutoff. No overlap. Original global radius proof may be committed as preliminary checkpoint but is not the requested lowering input. Write precise band type and actual compile; one gate at completed band checkpoint, no repeated oldmodule validation.

Mathematical source verified by ROOT: actual reference exists_trajectoryCutoff' has band-qualified partition/no-common and exact same band-qualified values. Root's earlier dispatch omitted this essential qualification. Author must retain both formulations honestly and not hide stronger global assumptions. Nothing author has proved is invalidated by the correction.
