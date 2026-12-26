import Supplement.FullDegree.Levels
import Supplement.ClassicalParameters

/-!
# The binary field and the missing level inside a perpendicular space

The polar form is alternating over the binary field. If the
perpendicular space has more than half the ambient dimension,
it contains a representative of each required quadratic value.
Adding the fixed totally singular subspace preserves that value.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FullDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

theorem binary_one (q : Nat.card K = 2) {c : K} (h : c ≠ 0) : c = 1 :=
  ((Nat.card_eq_two_iff' (0 : K)).mp q).unique h one_ne_zero

theorem binary_self (O : Model K V) (q : Nat.card K = 2) (x : V) : O.B x x = 0 := by
  cases m : O.marked with
  | true =>
    have h : -(1:K) = 1 := binary_one q (neg_ne_zero.mpr one_ne_zero)
    rw [O.self m,two_mul,←one_mul (O.q x)]
    nth_rw 1 [←h]
    rw [neg_mul,neg_add_cancel]
  | false =>
    obtain ⟨t,h⟩ := (O.plain m).2 x
    have e : O.s.star t = t := by
      by_cases z : t = 0
      · rw [z,map_zero]
      have n : O.s.star t ≠ 0 := fun b => z (by
        rw [←O.s.star_star t,b,map_zero])
      exact (binary_one q n).trans (binary_one q z).symm
    rwa [e,add_sub_cancel_right] at h

theorem binary_even [Finite V] (O : Model K V) (q : Nat.card K = 2) :
    Even (finrank K V) := alternating_even O.B (binary_self O q)

variable [Finite K] [Finite V] {U : Submodule K V}

omit [Finite K] in
theorem binary_zero (O : Model K V) (q : Nat.card K = 2) (h : 3 ≤ finrank K U) :
    ∃ x ∈ U, x ≠ 0 ∧ O.q x = 0 := by
  letI : FiniteDimensional K U := Module.Finite.of_finite
  letI : Nontrivial U := finrank_pos_iff.mp (by omega : 0 < finrank K U)
  obtain ⟨x,n⟩ := exists_ne (0 : U)
  by_cases e : O.marked = false
  · exact ⟨x.val,x.property,fun e => n (Subtype.ext e),by
      rw [(O.plain e).1]; rfl⟩
  have m := Bool.eq_true_of_not_eq_false e
  let f := read O U x.val
  let g := LinearMap.toSpanSingleton K U x
  have b : ¬ LinearMap.ker f ≤ LinearMap.range g := by
    intro s
    have a := finrank_mono s
    have l := (LinearMap.range f).finrank_le
    have t := g.finrank_range_le
    have k := f.finrank_range_add_finrank_ker
    rw [finrank_self] at l t
    omega
  obtain ⟨y,hy,ny⟩ := Set.not_subset.mp
    (show ¬(LinearMap.ker f : Set U) ⊆ LinearMap.range g from b)
  have l : O.B x.val y.val = 0 := LinearMap.mem_ker.mp hy
  by_contra! a
  have p := binary_one q (a _ x.property (fun e => n (Subtype.ext e)))
  have r := binary_one q (a _ y.property (fun e => ny ⟨0,by rw [map_zero]; exact Subtype.ext e.symm⟩))
  apply a _ (U.add_mem x.property y.property)
  · intro e
    apply ny
    refine ⟨-1,?_⟩
    change (-1:K) • x = y
    rw [neg_one_smul]
    exact Subtype.ext (eq_neg_of_add_eq_zero_right e).symm
  rw [(O.extra m).2.2,p,r,l,add_zero]
  exact neg_eq_iff_add_eq_zero.mp (binary_one q (neg_ne_zero.mpr one_ne_zero))

theorem meet (O : Model K V) (q : Nat.card K = 2) (d : 2 * finrank K U < finrank K V)
    (x : V) : ∃ v ∈ perp O.B U, O.q v = O.q x := by
  by_cases z : O.q x = 0
  · exact ⟨0,Submodule.zero_mem _,(q_origin O).trans z.symm⟩
  have h : O.marked = true := by
    cases m : O.marked
    · exact False.elim (z (by rw [(O.plain m).1]; rfl))
    rfl
  by_contra! a
  have k (v : V) (m : v ∈ perp O.B U) : O.q v = 0 := by
    by_contra n
    exact a v m ((binary_one q n).trans (binary_one q z).symm)
  have t : Totally O (perp O.B U) := by
    refine ⟨?_,k⟩
    intro v m w n
    have l := k _ (Submodule.add_mem _ m n)
    rwa [(O.extra h).2.2,k v m,k w n,zero_add,zero_add] at l
  have l := t.small
  have b := codimension O.B U
  omega

abbrev Shell (O : Model K V) (x : V) := {y : V // O.B y y = O.B x x ∧ O.q y = O.q x}

theorem count_with_coset (x : V) (s : Totally O U) {v : V} (m : v ∈ perp O.B U)
    (l : O.B v v = O.B x x) (a : O.q v = O.q x) :
    Nat.card V + Nat.card K * Nat.card U ≤
      Nat.card (perp O.B U) + Nat.card K * Nat.card (Shell O x) := by
  let Y : Set V := {y | y ∉ perp O.B U ∧ O.B y y = O.B x x ∧ O.q y = O.q x}
  have h : Nat.card V ≤ Nat.card (perp O.B U) + Nat.card Y * Nat.card K := by
    rw [← Nat.card_congr (Submodule.topEquiv (R := K) (M := V)).toEquiv]
    exact slice s x le_top Y (fun _ _ n b e => ⟨n,b,e⟩)
  have t (u : U) : O.B (v+u.val) (v+u.val) = O.B x x := by
    have z := m _ u.property
    rw [O.B.add_left,O.B.add,O.B.add,l,z,O.B.flip_zero z,
      s.1 _ u.property _ u.property,add_zero,add_zero,add_zero]
  have e (u : U) : O.q (v + u.val) = O.q x := by
    cases t : O.marked
    · rw [(O.plain t).1]; rfl
    rw [(O.extra t).2.2,m _ u.property,a,s.2 _ u.property,add_zero,add_zero]
  have inside (u : U) : v+u.val ∈ perp O.B U :=
    Submodule.add_mem _ m (s.1 _ u.property)
  let f : Y ⊕ U → Shell O x := Sum.elim (fun y => ⟨y.val,y.property.2⟩)
    (fun u => ⟨v+u.val,t u,e u⟩)
  have inj : Function.Injective f := by
    rintro (y|u) (z|w) t
    · have h : y.val = z.val := congrArg (fun z : Shell O x => z.val) t
      exact congrArg Sum.inl (Subtype.ext h)
    · have h : y.val = v+w.val := congrArg Subtype.val t
      exact False.elim (y.property.1 (h.symm ▸ inside w))
    · have h : v+u.val = z.val := congrArg Subtype.val t
      exact False.elim (z.property.1 (h ▸ inside u))
    have h : v+u.val = v+w.val := congrArg Subtype.val t
    exact congrArg Sum.inr (Subtype.ext (add_left_cancel h))
  have b := Nat.card_le_card_of_injective f inj
  rw [Nat.card_sum] at b
  rw [mul_comm (Nat.card Y)] at h
  refine (Nat.add_le_add_right h _).trans ?_
  rw [add_assoc,←Nat.left_distrib]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _

theorem binary_shell (x : V) (q : Nat.card K = 2)
    (s : Totally O U) (r : 2 * finrank K U < finrank K V ∨ O.q x = 0) :
    2 ^ finrank K V + 2 * 2 ^ finrank K U ≤
      2 ^ (finrank K V - finrank K U) + 2 * Nat.card (Shell O x) := by
  have b : ∃ v ∈ perp O.B U, O.q v = O.q x := by
    rcases r with k|k
    · exact meet O q k x
    exact ⟨0,Submodule.zero_mem _,(q_origin O).trans k.symm⟩
  obtain ⟨v,m,a⟩ := b
  have h := count_with_coset x s m ((binary_self O q _).trans (binary_self O q _).symm) a
  have p : finrank K (perp O.B U) = finrank K V - finrank K U := by
    have := codimension O.B U
    omega
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V),
    Module.natCard_eq_pow_finrank (K := K) (V := perp O.B U),
    Module.natCard_eq_pow_finrank (K := K) (V := U),q,p] at h
  exact h

theorem wide_shell (s : Totally O U) {c : ℕ} (w : c+1 ≤ Nat.card K ^ finrank K U)
    (d : 1 ≤ finrank K V) (x : V) :
    c * Nat.card K ^ (finrank K V - 1) ≤ (c+1) * Nat.card (Shell O x) := by
  let f : Level O x → Shell O x := fun y => ⟨y.val,y.property.2⟩
  have i : Function.Injective f := by
    intro y z h
    have e : y.val = z.val := congrArg (fun z : Shell O x => z.val) h
    exact Subtype.ext e
  exact (wide s w d x).trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective f i))

theorem lower (O : Model K V) (d : 7 ≤ finrank K V) (x : V) :
    15 * Nat.card K ^ (finrank K V - 1) ≤ 16 * Nat.card (Shell O x) := by
  have w (U : Submodule K V) (s : Totally O U) (u : 16 ≤ Nat.card K ^ finrank K U) :=
    wide_shell s (c := 15) u (by omega) x
  by_cases b : 9 ≤ finrank K V
  · obtain ⟨U,r,t,p⟩ := room O 4 (by omega)
    exact w U ⟨t,p⟩ ((show 16 ≤ 2^4 by decide).trans
      ((Nat.pow_le_pow_left Finite.one_lt_card 4).trans (Nat.pow_le_pow_right Nat.card_pos r)))
  obtain ⟨U,r,t,p⟩ := room O 3 (by omega)
  by_cases c : 4 ≤ finrank K U
  · exact w U ⟨t,p⟩ ((show 16 ≤ 2^4 by decide).trans
      ((Nat.pow_le_pow_left Finite.one_lt_card 4).trans (Nat.pow_le_pow_right Nat.card_pos c)))
  have q : 2 ≤ Nat.card K := Finite.one_lt_card
  rcases q.eq_or_lt with a|a
  · obtain ⟨k,h⟩ := binary_even O a.symm
    have e : finrank K V = 8 := by omega
    rw [←a,e]
    have h := binary_shell x a.symm (U := U) ⟨t,p⟩ (Or.inl (by omega))
    rw [e,show finrank K U = 3 by omega] at h
    omega
  exact w U ⟨t,p⟩ ((show 16 ≤ 3^3 by decide).trans
    ((Nat.pow_le_pow_left a 3).trans (Nat.pow_le_pow_right Nat.card_pos r)))

end QIso.Supplement.FullDegree
