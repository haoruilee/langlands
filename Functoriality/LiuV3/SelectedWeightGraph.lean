/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.CentralGraphEmbeddings
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation

/-!
# From generating center characters to the antidiagonal graph

The paper uses inverse restrictions of selected weights as the second
coordinate of the graph of the center. This step proves the requisite
closed immersion from generation on the character lattice, rather than
assuming it at the group-scheme level. Identifying the center lattice of
the paper's particular simply connected group is a separate prerequisite.
-/

namespace LiuV3
open CategoryTheory TauCeti
universe u
noncomputable section

variable {k : Type u} [Field k]
variable (G : _root_.CommHopfAlgCat.{u} k)
variable {M A : Type u} [CommGroup M] [CommGroup A]
variable (e : centerAlgebra G ≅ _root_.CommHopfAlgCat.of k (MonoidAlgebra k A))
variable (w : M →* A)

/-- Pullback along z ↦ (w_i(z)⁻¹)_i for the supplementary torus D(M).
Here w sends lattice generators to the restrictions of the selected weights. -/
def selectedWeightGraph :
    _root_.CommHopfAlgCat.of k (MonoidAlgebra k M) ⟶ centerAlgebra G :=
  _root_.CommHopfAlgCat.ofHom
    (MonoidAlgebra.mapDomainBialgHom k (invMonoidHom.comp w)) ≫ e.inv

theorem selectedWeightGraph_surjective (hw : Function.Surjective w) :
    Function.Surjective (selectedWeightGraph G e w).hom := by
  have hwi : Function.Surjective (invMonoidHom.comp w) := by
    intro a
    obtain ⟨m, hm⟩ := hw a⁻¹
    exact ⟨m, by simp [hm]⟩
  have hmap := MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k hwi
  intro x
  obtain ⟨y, hy⟩ := hmap (e.hom.hom x)
  refine ⟨y, ?_⟩
  change e.inv.hom ((MonoidAlgebra.mapDomainBialgHom k (invMonoidHom.comp w)) y) = x
  rw [hy]
  exact DFunLike.congr_fun (congrArg (fun f => f.hom) e.hom_inv_id) x

/-- The selected-weight generation hypothesis implies a closed immersion
of G into its scheme-theoretic central enlargement. -/
theorem selectedWeightEnlargementLeft_surjective (hw : Function.Surjective w) :
    Function.Surjective (centralEnlargementLeft G
      (_root_.CommHopfAlgCat.of k (MonoidAlgebra k M))
      (selectedWeightGraph G e w)).hom :=
  centralEnlargementLeft_surjective _ _ _ (selectedWeightGraph_surjective G e w hw)

end
end LiuV3

#print axioms LiuV3.selectedWeightGraph
#print axioms LiuV3.selectedWeightGraph_surjective
#print axioms LiuV3.selectedWeightEnlargementLeft_surjective
