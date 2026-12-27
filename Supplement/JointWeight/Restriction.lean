import Supplement.JointWeight.Bounds
import Quasigroup.NormalGateMaximum

/-!
# The same maximal soluble restriction from an order estimate

The permutation and the coordinate automorphisms are counted
separately. No generating pair is selected. The resulting normal
subgroup has the original restriction specification, including
the normal-closure test for every generating list.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.JointWeight
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

open Coordinate
variable {G : Type u} [Group G] [Finite G]

def AutBound (k : ℕ) : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    Nat.card (MulAut T) ≤ Nat.card T ^ k

variable {k : ℕ}

theorem fixed (a : AutBound.{u} k) (h : Reduced G) :
    bits (permute (socle G)).ker ≤ k * xi G := by
  let U := socle G
  have c := Nat.card_le_card_of_injective _ (quotientAction_injective h.separate)
  rw [Nat.card_pi] at c
  have m := monotone Nat.card_pos (c.trans
    (prod_le_prod' (s := univ) fun i _ => a i.Factor i.nonab))
  rw [prod_pow,lg_pow] at m
  have u : lg (∏ i : Coordinate U, Nat.card i.Factor) ≤ xi G := by
    rw [lg,Nat.cast_prod,Real.logb_prod _ _ (fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne')]
    exact section_bound nonab U (evaluate U) Coordinate.surjective
  exact m.trans (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _))

theorem socle_automorphisms (a : AutBound.{u} k) (h : Reduced G) {x : ℝ} (b : xi G ≤ x) :
    bits (MulAut (socle G)) ≤ x * (k + Real.logb 2 (2+x)) := by
  let f := permute (socle G)
  have count := h.count.trans ((omega_le_xi _).trans ((xi_subgroup (socle G)).trans b))
  have k := (fixed a h).trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))
  have e := bits_extension f.rangeRestrict f.rangeRestrict_surjective
  rw [MonoidHom.ker_rangeRestrict] at e
  rw [e]
  exact (add_le_add k (perm_bits_bound count f.range)).trans_eq (by ring)

open NormalGate in
theorem by_order (a : AutBound.{u} k) (N : Subgroup G) [N.Normal] :
    ∃ J : Subgroup G, Restriction N J ∧
      Real.logb 2 J.index ≤ xi N * (k + Real.logb 2 (2 + xi N)) := by
  obtain ⟨T,_,_,q,onto,sol,h⟩ := reduced_quotient N
  obtain ⟨ψ,comm⟩ := h.conjugation N q onto
  have eq : ψ.ker.subgroupOf N = q.ker := by
    ext x
    change ψ x.val = 1 ↔ q x = 1
    rw [comm,← map_one (onSocle T)]
    exact h.faithful.eq_iff
  have s : IsSolvable (N ⊓ ψ.ker : Subgroup G) := by
    haveI : IsSolvable (ψ.ker.subgroupOf N) := eq.symm ▸ sol
    let f : (N ⊓ ψ.ker : Subgroup G) →* (ψ.ker.subgroupOf N) :=
      (inclusion (show N ⊓ ψ.ker ≤ N from inf_le_left)).codRestrict _
        (fun x => x.property.2)
    apply solvable_of_solvable_injective (f := f)
    exact fun _ _ e => Subtype.ext (congrArg (fun t : ψ.ker.subgroupOf N => t.val.val) e)
  have m (M : Subgroup N) (nm : M.Normal) (sm : IsSolvable M) : M ≤ ψ.ker.subgroupOf N := by
    rw [eq]
    apply (Subgroup.map_eq_bot_iff _).mp
    exact h _ (nm.map q onto) (solvable_of_surjective (q.subgroupMap_surjective _))
  let J := gate N (N ⊓ ψ.ker)
  have l : J.index ≤ ψ.ker.index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Subgroup.index_dvd_of_le (contained N ψ.ker))
  refine ⟨J,⟨normal _ _,kernel s,fun B _ r => maximum m B r,
    fun _ span => detected s m span⟩,?_⟩
  exact (monotone (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) l).trans
    ((kernel_index_bits ψ).trans (socle_automorphisms a h (xi_quotient q onto)))

open NormalGate in
theorem restriction (a : AutSquare.{u}) (N : Subgroup G) [N.Normal] :
    ∃ J : Subgroup G, Restriction N J ∧
      Real.logb 2 J.index ≤ xi N * (2 + Real.logb 2 (2 + xi N)) := by
  simpa only [Nat.cast_ofNat] using by_order (k := 2) a N

end QIso.Supplement.JointWeight
