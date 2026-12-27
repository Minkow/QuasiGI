import Supplement.Octads.Kernel

/-!
# Small-index subgroups on at least seven letters

The action on at most six cosets kills every element of
order seven. Two overlapping transpositions therefore have
equal images. Their product and all of its conjugates lie
in the kernel.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {Y : Type u} [Finite Y]

theorem narrow (H : Subgroup (Perm Y)) (s : 7 ≤ Nat.card Y)
    (l : H.index ≤ 6) : H.index ∣ 2 := by
  letI := Fintype.ofFinite Y
  letI : Nontrivial Y := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let ρ := toPermHom (Perm Y) ((Perm Y) ⧸ H)
  have m : 7 ∣ Nat.card (Perm Y) := by
    rw [Nat.card_perm,Nat.Prime.dvd_factorial (by decide : Nat.Prime 7)]
    exact s
  obtain ⟨g,e⟩ := exists_prime_orderOf_dvd_card' 7 m
  have p : ρ g = 1 := by
    have d := orderOf_map_dvd ρ g
    rw [e] at d
    apply orderOf_eq_one_iff.mp
    refine ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ d).resolve_right ?_
    intro k
    have w := orderOf_dvd_natCard (ρ g)
    rw [k,Nat.card_perm,←H.index_eq_card,Nat.Prime.dvd_factorial
      (by decide : Nat.Prime 7)] at w
    omega
  obtain ⟨x,h⟩ : ∃ x, g (g x) ≠ x := by
    by_contra! u
    have a : g^2 = 1 := by rw [sq]; exact Equiv.ext u
    have d := orderOf_dvd_of_pow_eq_one a
    rw [e] at d
    omega
  have f : g x ≠ x := fun k => h (by rw [k,k])
  let z := swap (g x) (g (g x)) * swap (g x) x
  have t : z.IsThreeCycle :=
    Perm.isThreeCycle_swap_mul_swap_same (g.injective.ne f.symm) f h
  have a : ρ z = 1 := by
    unfold z
    rw [swap_apply_apply g x (g x),swap_comm (g x) x,
      map_mul,map_mul,map_mul,map_inv,p,one_mul,inv_one,mul_one,←map_mul,swap_mul_self,map_one]
  have u : alternatingGroup Y ≤ H := by
    apply le_trans _ H.normalCore_le
    rw [normalCore_eq_ker,←Perm.closure_three_cycles_eq_alternating,closure_le]
    intro b r
    have i := Perm.isConj_of_cycleType_eq (t.trans (show b.IsThreeCycle from r).symm)
    obtain ⟨c,j⟩ := i
    have v := congrArg ρ (show c.val * z = b * c.val from j)
    rw [map_mul,a,mul_one,map_mul] at v
    exact MonoidHom.mem_ker.mpr (mul_right_cancel (v.symm.trans (one_mul _).symm))
  rw [←alternatingGroup.index_eq_two (α := Y)]
  exact index_dvd_of_le u

end QIso.Supplement.Witt
