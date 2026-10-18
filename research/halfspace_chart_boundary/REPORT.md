# Half-space chart frontier and interior

Author FINAL PASS. Source SHA8434d624e64d897bc15aa65eb0c1c4e2eaeb1aa288dbcda9367769c22e143a51,7public declarations; official Lean4.35.0 fresh whole source zero diagnostics, all7queries only propext/Classical.choice/Quot.sound,3054actualheaders3090trackedhashes stable. Complete evidence is evidence/verification.json. Independent review is separate.

The coordinate projection ((x,z),y) -> z is continuous and open, being a composition of the two actual product projections. Its inverse image of the real closed ray [0,infinity) therefore has ambient frontier precisely the coordinate plane z=0, and ambient interior precisely z>0. These identities use the native open-map frontier/interior inverse-image theorems and the actual frontier/interior of Ici0.

For any genuine open partial homeomorphism e:X->Real3 and any full set A, the sole geometric premise states exact membership x in A iff e(x) has nonnegative flat coordinate for every x in e.source. That premise is precisely the native e.IsImage A halfSpace property (with its correct equivalence direction). Native IsImage.frontier/interior then transport actual ambient frontier and interior, not only relative boundaries or an arbitrarily chosen parametrized surface. The final image identity is e(source intersect frontier A)=target intersect zero plane, with both inclusions inherited from the same exact IsImage property.

These are generic implications with explicit hypotheses, not an assertion that a particular embedded ball already has such a chart. The actual seam-edge consumer must supply a proved OpenPartialHomeomorph and the complete actual sphereBall membership theorem. No local-flatness assumption, replacement boundary definition or global collar is introduced.
