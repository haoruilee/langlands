/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.TorusQuotient
import Mathlib.Data.ZMod.Basic

/-!
# Characteristic-two regression

For type A1 the character lattice is ℤ and the root lattice is 2ℤ.
The central graph sequence must therefore make sense over 𝔽₂, where
the center μ₂ is nonreduced. This is only a torus-quotient regression,
not a proof of the full type-A1 reductive enlargement.
-/

namespace LiuV3

def rankOneRootLattice : AddSubgroup ℤ := AddSubgroup.zmultiples 2

theorem rankOneTorusGraph_exact_charTwo : TauCeti.CommHopfAlgCat.IsShortExact
    (_root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom (ZMod 2)
      (torusCharacterInclusion rankOneRootLattice (AddMonoidHom.id ℤ))))
    (_root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom (ZMod 2)
      (torusGraphRestriction rankOneRootLattice (AddMonoidHom.id ℤ)))) :=
  torusGraph_exact rankOneRootLattice (AddMonoidHom.id ℤ) (ZMod 2)

end LiuV3

#print axioms LiuV3.rankOneTorusGraph_exact_charTwo
