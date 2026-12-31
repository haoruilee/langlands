/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.Automorphic.CompactOpenMean

/-!
# Local ellipticity of topologically trivialized extensions

For a continuous section of a quotient with locally elliptic kernel and
quotient, a compact set can be put inside a compact open subgroup: bound
the section's defects and the compact set's kernel coordinates, bound all
their conjugates by the section on a compact open quotient subgroup, and
intersect the conjugated compact open kernel subgroup. This intersection
is stable under the section because its conjugation defects belong to it.
-/
namespace LiuV3
open CategoryTheory TauCeti Functoriality Topology Set
open scoped Pointwise

variable {E Q : Type*} [Group E] [Group Q] [TopologicalSpace E] [TopologicalSpace Q]
  [IsTopologicalGroup E] [IsTopologicalGroup Q]
  (p : E →* Q) (hp : Continuous p) (s : Q → E) (hs : Continuous s)
  (hps : ∀ q, p (s q) = q) (hs1 : s 1 = 1)

private def kerPart (x : E) : p.ker :=
  ⟨x * (s (p x))⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hps, mul_inv_cancel]⟩

include hp hs in
private theorem continuous_kerPart : Continuous (kerPart p s hps) :=
  Continuous.subtype_mk (continuous_id.mul ((hs.comp hp).inv)) _

private def sectionConj (q : Q) : p.ker →* p.ker where
  toFun n := ⟨s q * n * (s q)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hps,
      MonoidHom.mem_ker.mp n.property, mul_one, mul_inv_cancel]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by change s q * (x * y : p.ker) * (s q)⁻¹ =
    (s q * x * (s q)⁻¹) * (s q * y * (s q)⁻¹); simp only [Subgroup.coe_mul]; group)

include hs in
private theorem continuous_sectionConj :
    Continuous (fun z : Q × p.ker => sectionConj p s hps z.1 z.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : Q × p.ker => s z.1 * (z.2 : E) * (s z.1)⁻¹)
  exact ((hs.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)).mul
    (hs.comp continuous_fst).inv

private def sectionDefect (q r : Q) : p.ker :=
  ⟨s q * s r * (s (q*r))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hps, hps, hps, mul_inv_cancel]⟩

include hs in
private theorem continuous_sectionDefect :
    Continuous (fun z : Q × Q => sectionDefect p s hps z.1 z.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : Q × Q => s z.1 * s z.2 * (s (z.1 * z.2))⁻¹)
  exact ((hs.comp continuous_fst).mul (hs.comp continuous_snd)).mul
    (hs.comp (continuous_fst.mul continuous_snd)).inv

private theorem conj_conj (q r : Q) (n : p.ker) :
    sectionConj p s hps q (sectionConj p s hps r n) =
      sectionDefect p s hps q r * sectionConj p s hps (q*r) n *
        (sectionDefect p s hps q r)⁻¹ := by
  apply Subtype.ext
  dsimp [sectionConj, sectionDefect]
  group

private theorem kerPart_mul (x y : E) :
    kerPart p s hps (x*y) = kerPart p s hps x *
      sectionConj p s hps (p x) (kerPart p s hps y) * sectionDefect p s hps (p x) (p y) := by
  apply Subtype.ext
  dsimp [kerPart, sectionConj, sectionDefect]
  rw [map_mul]
  group

include hs1 in
private theorem kerPart_inv (x : E) :
    kerPart p s hps x⁻¹ = (sectionDefect p s hps (p x)⁻¹ (p x))⁻¹ *
      sectionConj p s hps (p x)⁻¹ (kerPart p s hps x)⁻¹ := by
  apply Subtype.ext
  dsimp [kerPart, sectionConj, sectionDefect]
  rw [map_inv, inv_mul_cancel, hs1]
  group

include hp hs hps hs1 in
/-- Locally elliptic kernel and quotient imply local ellipticity of the
extension when it has a continuous pointed section. The section is not
required to be a homomorphism. -/
theorem isLocallyElliptic_of_section [IsLocallyElliptic p.ker] [IsLocallyElliptic Q] :
    IsLocallyElliptic E := by
  constructor
  intro S hS
  obtain ⟨D,hD⟩ := IsLocallyElliptic.exists_compactOpenSubgroup_subset (hS.image hp)
  let J : CompactOpenSubgroup p.ker := Classical.choice inferInstance
  let B : Set p.ker :=
    kerPart p s hps '' S ∪
    (fun z : Q × Q => sectionDefect p s hps z.1 z.2) '' ((D : Set Q) ×ˢ (D : Set Q)) ∪ J
  have hB : IsCompact B :=
    ((hS.image (continuous_kerPart p hp s hs hps)).union
      ((D.isCompact.prod D.isCompact).image (continuous_sectionDefect p s hs hps))).union J.isCompact
  obtain ⟨K, hK⟩ := IsLocallyElliptic.exists_compactOpenSubgroup_subset
    ((D.isCompact.prod hB).image (continuous_sectionConj p s hs hps))
  let L : Subgroup p.ker :=
    ⨅ q : D.toSubgroup, K.toSubgroup.comap (sectionConj p s hps q)
  have hL (n : p.ker) : n ∈ L ↔ ∀ q : D.toSubgroup, sectionConj p s hps q n ∈ K := by
    simp [L, Subgroup.mem_iInf]
  have hBL : B ⊆ (L : Set p.ker) := by
    intro n hn
    exact (hL n).mpr fun q => hK ⟨(q,n), ⟨q.property, hn⟩, rfl⟩
  have hLK : L ≤ K.toSubgroup := by
    intro n hn
    have hh := (hL n).mp hn (1 : D.toSubgroup)
    have he : sectionConj p s hps (1 : Q) n = n := by
      apply Subtype.ext
      simp [sectionConj, hs1]
    change n ∈ K
    simpa only [Subgroup.coe_one, he] using hh
  have hLo : IsOpen (L : Set p.ker) :=
    Subgroup.isOpen_mono (show J.toSubgroup ≤ L from fun _ hn => hBL (Or.inr hn)) J.isOpen
  have hLc : IsCompact (L : Set p.ker) :=
    K.isCompact.of_isClosed_subset (L.isClosed_of_isOpen hLo) hLK
  have hd (q r : Q) (hq : q ∈ D) (hr : r ∈ D) : sectionDefect p s hps q r ∈ L :=
    hBL (Or.inl (Or.inr ⟨(q,r),⟨hq,hr⟩,rfl⟩))
  have hc (q : Q) (hq : q ∈ D) (n : p.ker) (hn : n ∈ L) :
      sectionConj p s hps q n ∈ L := by
    apply (hL _).mpr
    intro r
    rw [conj_conj]
    have h1 : sectionDefect p s hps (r : Q) q ∈ K := hLK (hd r q r.property hq)
    have h2 : sectionConj p s hps ((r : Q) * q) n ∈ K :=
      (hL n).mp hn ⟨r*q, D.mul_mem r.property hq⟩
    exact K.mul_mem (K.mul_mem h1 h2) (K.inv_mem h1)
  let M : Subgroup E :=
    {
    carrier := {x | p x ∈ D ∧ kerPart p s hps x ∈ L}
    one_mem' := by
      refine ⟨by rw [map_one]; exact D.one_mem, ?_⟩
      have he : kerPart p s hps (1 : E) = 1 := by
        apply Subtype.ext
        simp [kerPart, hs1]
      rw [he]
      exact L.one_mem
    mul_mem' := by
      rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      refine ⟨by rw [map_mul]; exact D.mul_mem hx hy, ?_⟩
      rw [kerPart_mul p s hps]
      exact L.mul_mem (L.mul_mem hx' (hc (p x) hx _ hy')) (hd _ _ hx hy)
    inv_mem' := by
      rintro x ⟨hx,hx'⟩
      refine ⟨by rw [map_inv]; exact D.inv_mem hx, ?_⟩
      rw [kerPart_inv p s hps hs1]
      exact L.mul_mem (L.inv_mem (hd _ _ (D.inv_mem hx) hx))
        (hc _ (D.inv_mem hx) _ (L.inv_mem hx')) }
  have hMo : IsOpen (M : Set E) :=
    (D.isOpen.preimage hp).inter (hLo.preimage (continuous_kerPart p hp s hs hps))
  have hMc : IsCompact (M : Set E) := by
    have he : (M : Set E) = (fun z : p.ker × Q => (z.1 : E) * s z.2) ''
        ((L : Set p.ker) ×ˢ (D : Set Q)) := by
      ext x
      constructor
      · rintro ⟨hx,hx'⟩
        exact ⟨(kerPart p s hps x, p x),⟨hx',hx⟩, by
          change x * (s (p x))⁻¹ * s (p x) = x
          group⟩
      · rintro ⟨⟨n,q⟩,⟨hn,hq⟩,rfl⟩
        have hpq : p ((n : E) * s q) = q := by
          rw [map_mul, MonoidHom.mem_ker.mp n.property, hps, one_mul]
        refine ⟨hpq.symm ▸ hq, ?_⟩
        have hh : kerPart p s hps ((n : E) * s q) = n := by
          apply Subtype.ext
          change (n : E) * s q * (s (p ((n : E) * s q)))⁻¹ = n
          rw [hpq, mul_inv_cancel_right]
        rwa [hh]
    rw [he]
    exact (hLc.prod D.isCompact).image
      ((continuous_subtypeVal.comp continuous_fst).mul (hs.comp continuous_snd))
  refine ⟨⟨⟨M, hMo⟩, hMc⟩, fun x hx => ?_⟩
  exact ⟨hD ⟨x,hx,rfl⟩, hBL (Or.inl (Or.inl ⟨x,hx,rfl⟩))⟩

end LiuV3

#print axioms LiuV3.isLocallyElliptic_of_section
