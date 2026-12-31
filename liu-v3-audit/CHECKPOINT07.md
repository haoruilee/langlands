# Checkpoint 07 — arbitrary-characteristic reductivity of the actual graph enlargement

Lemma 11.1(1), v3 pp. 146–148. The constructed quotient J is proved
smooth, geometrically connected and reductive over the original
ground field, with no characteristic-zero assumption. The
graph of the full scheme-theoretic center defines a central isogeny
from G × T to J; the kernel is finite because the center of a
semisimple group is finite, not because it is reduced.

The proof of reductivity does not apply a characteristic-zero
image theorem. Let T' be the actual normal-coinvariant quotient
of the supplementary torus T by the embedded scheme center of G.
The coordinate map T' → T is faithfully flat and finite, and T'
is a torus. The adjoint quotient G_ad of G is semisimple by the
arbitrary-characteristic central-isogeny theorem in TauCeti.
The product quotient G × T → G_ad × T' kills the graph and
therefore factors through J. The resulting map J → G_ad × T' is
a finite faithfully flat morphism: finite descends through an
injective coordinate map from a Noetherian source, and dominance
implies faithful flatness for group-scheme coordinate maps over
a field. The source J is smooth and geometrically connected, and
the target G_ad × T' is reductive. TauCeti's arbitrary-characteristic
isogeny-cover theorem gives reductivity of J.

## New audited modules
- CentralGraphGeometry.lean (3 declarations): central isogeny,
  smoothness, geometric connectedness of the actual quotient.
- CentralGraphReductivity.lean (7 declarations): torus quotient exactness,
  its isogeny, the product quotient isogeny, graph annihilation,
  factorization, reductive-cover isogeny, and actual reductivity of J.
  The surjectivity of the inverse selected-character graph on
  coordinate algebras is the paper's generation condition, already
  established in CanonicalCenter.lean; no reducedness of the
  center or characteristic restriction is imposed.

These results do not yet assert that J is split; identifying its
maximal torus, roots and coroots, derived group and center (the latter two
since addressed generically in checkpoint 08), the
shifted basis with automorphisms, cocharacter formula and exceptional
root cases, and dual group remains open. Lemma 8.1 is as in
checkpoint 06.

## Verification
Both new modules separately passed `lake env lean --trust=0`;
each printed transitive axiom set is exactly `propext, Classical.choice,
Quot.sound`. Combined historical strict-check outputs cover 156
listed declarations. Aggregate Audit module not rerun from a clean
environment.
- `lake build Functoriality.LiuV3.CentralGraphGeometry`: 13876 jobs, success.
- `lake build Functoriality.LiuV3.CentralGraphReductivity`: 15462 jobs, success.
