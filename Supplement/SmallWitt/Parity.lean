import Supplement.SmallWitt.Eleven

/-!
# Two cycles of length four

A permutation whose fourth power is the identity and whose
square has the same support has only four-cycles off its
fixed set. Eight moved letters therefore give positive sign.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

section
variable {X : Type u} [Fintype X] [DecidableEq X]

theorem sign_four {τ : Perm X} (p : τ^4 = 1)
    (s : ∀ x, (τ^2) x = x → τ x = x) (n : τ.support.card = 8) :
    Perm.sign τ = 1 := by
  have v : 2 ∉ τ.cycleType := by
    intro m
    obtain ⟨c,g,rfl,d,e,w⟩ := Perm.mem_cycleType_iff.mp m
    have a : c^2 = 1 := by rw [←w,←e.orderOf,pow_orderOf_eq_one]
    obtain ⟨x,h,_⟩ := e
    have b := (d x).resolve_left h
    have u := s x (by rw [d.commute.mul_pow,a,one_mul,pow_two,Perm.mul_apply,b,b])
    rw [Perm.mul_apply,b] at u
    exact h u
  have t : τ.cycleType = Multiset.replicate τ.cycleType.card 4 := by
    refine Multiset.eq_replicate.mpr ⟨rfl,fun j h => ?_⟩
    have m := (Perm.dvd_of_mem_cycleType h).trans (orderOf_dvd_of_pow_eq_one p)
    have l := Perm.two_le_of_mem_cycleType h
    have b := Nat.le_of_dvd (by decide) m
    by_contra e
    have c := Nat.le_of_dvd (by omega : 0 < 4-j) (Nat.dvd_sub m (dvd_refl j))
    exact v (by rw [show j=2 by omega] at h; exact h)
  have h := τ.sum_cycleType
  rw [n,t,Multiset.sum_replicate,smul_eq_mul] at h
  rw [Perm.sign_of_cycleType,τ.sum_cycleType,n,show τ.cycleType.card=2 by omega]
  decide

end

/-!
## A transposition on three letters cannot lift to order four

Removing the transposition would leave a permutation of positive
sign on eight letters. This contradicts the parity of the action.
-/
section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Eleven
variable (D : Eleven G X) [Finite X]
include D

theorem flip_squared (v : Signed G X) {x y z : X} (xy : x ≠ y)
    (xz : x ≠ z) (yz : y ≠ z) {a : G} (f : a • x = y) (g : a • y = x)
    (w : a • z = z) (h : a^4 = 1) : a^2 = 1 := by
  by_contra b
  letI := Fintype.ofFinite X
  let σ := toPermHom G X a
  let τ := σ * swap x y
  have s : Commute σ (swap x y) := by
    change σ * swap x y = _
    rw [mul_swap_eq_swap_mul,show σ x = y from f,show σ y = x from g,swap_comm]
  have r : τ^2 = toPermHom G X (a^2) := by
    rw [show τ = σ * swap x y from rfl,s.mul_pow,pow_two (swap x y),swap_mul_self,mul_one,
      map_pow]
  have l : τ^4 = 1 := by
    rw [show 4=2*2 by decide,pow_mul,r,←map_pow,←pow_mul,show 2*2=4 by decide,h,map_one]
  have j : ({x,y,z} : Set X).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (show x ∉ ({y,z} : Set X) from not_or.mpr ⟨xy,xz⟩),
      Set.ncard_pair yz]
  have t : ({x,y,z} : Set X) ⊆ Function.fixedPoints τ := by
    rintro u (rfl|rfl|rfl)
    · change σ (swap _ _ _) = _; rw [swap_apply_left]; exact g
    · change σ (swap _ _ _) = _; rw [swap_apply_right]; exact f
    change σ (swap x y _) = _
    rw [swap_apply_of_ne_of_ne (Ne.symm xz) (Ne.symm yz)]
    exact w
  have k : Function.fixedPoints τ ⊆ Function.fixedPoints (τ^2 : Perm X) := by
    intro u m
    change (τ^2) u = u
    rw [pow_two,Perm.mul_apply,show τ u = u from m,show τ u = u from m]
  have m := D.few b
  rw [←r,Nat.card_coe_set_eq] at m
  have i := Set.ncard_le_ncard t
  rw [j] at i
  have o := Set.eq_of_subset_of_ncard_le k (m.trans i)
  have d : Nat.card (Function.fixedPoints τ) = 3 := by
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard k |>.trans m).antisymm i
  have u : Fintype.card X = 11 := by rw [←Nat.card_eq_fintype_card,D.size]
  rw [Nat.card_eq_fintype_card,Perm.card_fixedPoints,Perm.sum_cycleType,u] at d
  have a' := sign_four l (fun _ m => o.ge m) (by omega)
  rw [show τ = σ * swap x y from rfl,map_mul,show Perm.sign σ = 1 from v a,
    Perm.sign_swap xy,one_mul] at a'
  exact (by decide : (-1 : ℤˣ) ≠ 1) a'

end Eleven

end

/-!
## A coset of involutions

If every element of a coset is an involution, conjugation by
one of them acts by inversion on the subgroup. The subgroup is
abelian. In exponent four both the kernel and the image of
squaring consist of elements of order at most two.
-/
section
variable {G : Type v} [Group G]

theorem fourth_power (u : ¬∃ b : G, orderOf b = 8) {g : G} (h : g^16 = 1) :
    g^4 = 1 := by
  have m : g^8 = 1 := by
    by_contra n
    exact u ⟨g^2,orderOf_eq_prime_pow (p := 2) (n := 2)
      (by rw [←pow_mul]; exact n) (by rw [←pow_mul]; exact h)⟩
  by_contra e
  exact u ⟨g,orderOf_eq_prime_pow (p := 2) (n := 2) e m⟩

theorem coset_inverts {H : Subgroup G} {a : G} (t : ∀ g : H, (a*g.val)^2 = 1)
    (g : H) : MulAut.conj a g.val = g.val⁻¹ := by
  have v : a * a = 1 := by simpa only [coe_one,mul_one,pow_two] using t 1
  have u := t g
  rw [pow_two,←mul_assoc] at u
  rw [MulAut.conj_apply,inv_eq_of_mul_eq_one_right v]
  exact eq_inv_of_mul_eq_one_left u

theorem square_bound {H : Subgroup G} [Finite H] {a : G}
    (t : ∀ g : H, (a*g.val)^2 = 1) (r : ∀ g : H, g^4 = 1)
    (b : Nat.card {g : H // g^2 = 1} ≤ 2) : Nat.card H ≤ 4 := by
  have c (g h : H) : Commute g h := by
    have u := coset_inverts t (g*h)
    rw [coe_mul,map_mul,coset_inverts t,coset_inverts t,mul_inv_rev] at u
    exact Subtype.ext (inv_injective (by rw [coe_mul,coe_mul,mul_inv_rev,mul_inv_rev,u]))
  let f : H →* H := {
    toFun := (· ^ 2)
    map_one' := one_pow _
    map_mul' := fun x y => (c x y).mul_pow 2 }
  have k : Nat.card f.ker ≤ 2 := b
  let i (g : f.range) : {g : H // g^2 = 1} :=
    ⟨g.val,by obtain ⟨x,h⟩ := g.property; rw [←h]; exact (pow_mul x 2 2).symm.trans (r x)⟩
  have l := (Nat.card_le_card_of_injective i (fun x y u =>
    Subtype.ext (congrArg (fun t : {g : H // g^2 = 1} => t.val) u))).trans b
  rw [←f.ker.card_mul_index,Subgroup.index_ker]
  exact Nat.mul_le_mul k l

end

end QIso.Supplement.Witt
