/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.TorusLattice
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Exact

/-!
# A diagonalizable-group exact sequence for the torus quotient in (11.1)

Using the actual coordinate Hopf algebras, the sequence of character
lattices is reversed to a short exact sequence of affine group schemes.
The proof uses the full possibly nonreduced diagonalizable center D(X/Q).
No assertion about surjectivity on field-valued points is made.
-/

namespace LiuV3

open CategoryTheory TauCeti

universe u v

variable {X M : Type v} [AddCommGroup X] [AddCommGroup M]
variable (Q : AddSubgroup X) (W : M →+ X)

def torusCharacterInclusion :
    Multiplicative (enlargementCharacters Q W) →* Multiplicative (X × M) :=
  AddMonoidHom.toMultiplicative (enlargementCharacters Q W).subtype

def torusGraphRestriction :
    Multiplicative (X × M) →* Multiplicative (X ⧸ Q) :=
  AddMonoidHom.toMultiplicative (graphCharacterRestriction Q W)

theorem torusCharacterInclusion_injective :
    Function.Injective (torusCharacterInclusion Q W) := by
  intro a b hab
  exact Subtype.ext hab

theorem torusGraphRestriction_surjective :
    Function.Surjective (torusGraphRestriction Q W) :=
  graphCharacterRestriction_surjective Q W

theorem torusCharacterInclusion_range_eq_ker :
    (torusCharacterInclusion Q W).range = (torusGraphRestriction Q W).ker := by
  ext p
  constructor
  · rintro ⟨a, rfl⟩
    change graphCharacterRestriction Q W a.val = 0
    exact (graphCharacterRestriction_eq_zero Q W a.val).mpr a.property
  · intro hp
    change graphCharacterRestriction Q W (Multiplicative.toAdd p) = 0 at hp
    exact ⟨⟨Multiplicative.toAdd p, (graphCharacterRestriction_eq_zero Q W _).mp hp⟩, rfl⟩

/-- The actual quotient of the product of diagonalizable group schemes by
the graph is represented by the group algebra on the annihilating
character subgroup. The exactness here is scheme-theoretic. -/
theorem torusGraph_exact (k : Type u) [Field k] :
    TauCeti.CommHopfAlgCat.IsShortExact
      (_root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k (torusCharacterInclusion Q W)))
      (_root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k (torusGraphRestriction Q W))) :=
  TauCeti.DiagonalizableGroup.isShortExact_mapDomainBialgHom k
    (torusCharacterInclusion Q W) (torusGraphRestriction Q W)
    (torusCharacterInclusion_injective Q W)
    (torusGraphRestriction_surjective Q W)
    (torusCharacterInclusion_range_eq_ker Q W)

end LiuV3

#print axioms LiuV3.torusGraph_exact
