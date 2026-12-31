/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.SplitUnipotentDescent

/-! Pointwise verification of preimage diagrams of actual affine group
schemes. This is valid on every base algebra, not just field-valued points. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat WithConv
universe u
variable {F : Type u} [CommRing F]
variable {Q N K P L : _root_.CommHopfAlgCat.{u} F}
variable {p : Q ⟶ N} {i : N ⟶ K} {pL : P ⟶ L} {iL : L ⟶ K}
variable (j : N ⟶ L) (e : Q ⟶ P)

/-- A commuting diagram with the same split kernel represents the
preimage on all algebra-valued points. The only lifting fact needed is
the proved descent theorem for the split kernel. -/
theorem schemeExactDiagram_preimage_points
    (hN : IsShortExact p i) (hL : IsShortExact pL iL) (hK : SplitGaFiltered K)
    (hsq : p ≫ j = e ≫ pL) (hsqK : j ≫ iL = i)
    (R : Type u) [CommRing R] [Algebra F R]
    (g : WithConv (N →ₐ[F] R)) :
    (∃ x : WithConv (P →ₐ[F] R),
      BialgHom.mapDomain p.hom g = BialgHom.mapDomain e.hom x) ↔
      ∃ l : WithConv (L →ₐ[F] R), BialgHom.mapDomain j.hom l = g := by
  let pR := BialgHom.mapDomain (A := R) p.hom
  let pLR := BialgHom.mapDomain (A := R) pL.hom
  let iR := BialgHom.mapDomain (A := R) i.hom
  let iLR := BialgHom.mapDomain (A := R) iL.hom
  let jR := BialgHom.mapDomain (A := R) j.hom
  let eR := BialgHom.mapDomain (A := R) e.hom
  have hc : pR.comp jR = eR.comp pLR := by
    dsimp [pR,jR,eR,pLR]
    rw [← BialgHom.mapDomain_comp, ← BialgHom.mapDomain_comp,
      ← _root_.CommHopfAlgCat.hom_comp, ← _root_.CommHopfAlgCat.hom_comp, hsq]
  have hck : jR.comp iLR = iR := by
    dsimp [jR,iLR,iR]
    rw [← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp, hsqK]
  change (∃ x, pR g = eR x) ↔ ∃ l, jR l = g
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨l,hl⟩ := mapDomain_surjective_of_splitGaFiltered_kernel R hL hK x
    have hk : g*(jR l)⁻¹ ∈ pR.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,hx]
      have hpl : pR (jR l) = eR (pLR l) := DFunLike.congr_fun hc l
      rw [hpl,hl,mul_inv_cancel]
    obtain ⟨n,hn⟩ : ∃ n : WithConv (K →ₐ[F] R), iR n = g*(jR l)⁻¹ :=
      (hN.ker_mapPointsFunctor_app_eq_range (CommAlgCat.of F R)).le hk
    refine ⟨iLR n*l,?_⟩
    rw [map_mul]
    have hn' : jR (iLR n) = iR n := DFunLike.congr_fun hck n
    rw [hn',hn,inv_mul_cancel_right]
  · rintro ⟨l,rfl⟩
    exact ⟨pLR l,DFunLike.congr_fun hc l⟩

end LiuV3

#print axioms LiuV3.schemeExactDiagram_preimage_points
