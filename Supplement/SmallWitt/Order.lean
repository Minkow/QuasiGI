import Supplement.SmallWitt.Completion

/-!
# A nonidentity element moves at least three letters

If the support of a nonidentity permutation has size at most two,
the permutation is an involution. Its support violates the parity
condition on involutions.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X] [Finite X] [FaithfulSMul G X]

theorem EvenAction.moves (u : EvenAction G X) {g : G} (m : g ≠ 1) :
    3 ≤ (Function.fixedPoints (toPermHom G X g))ᶜ.ncard := by
  let A := Function.fixedPoints (toPermHom G X g)
  by_contra! b
  change Aᶜ.ncard < 3 at b
  have h : g ^ 2 = 1 := by
    apply eq_of_smul_eq_smul (α := X)
    intro x
    rw [sq,mul_smul,one_smul]
    by_cases t : g • x = x
    · rw [t,t]
    by_contra w
    have l : g • (g • x) ≠ g • x := (MulAction.injective g).ne t
    have c : ({x,g • x,g • (g • x)} : Set X) ⊆ Aᶜ :=
      Set.insert_subset_iff.mpr ⟨t,Set.insert_subset_iff.mpr ⟨l,
        Set.singleton_subset_iff.mpr ((MulAction.injective g).ne l)⟩⟩
    exact b.not_ge ((Set.ncard_eq_three.mpr ⟨_,_,_,Ne.symm t,Ne.symm w,Ne.symm l,rfl⟩).symm.trans_le
      (Set.ncard_le_ncard c))
  have j := u g (orderOf_eq_prime h m)
  change Nat.card A ≡ Nat.card X [MOD 4] at j
  rw [Nat.card_coe_set_eq] at j
  have z := Set.ncard_add_ncard_compl A
  unfold Nat.ModEq at j
  have y : A = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    (by rw [Set.ncard_univ]; omega)
  exact m (eq_of_smul_eq_smul (α := X) (fun x => by
    rw [one_smul]; exact (show x ∈ A from y.symm ▸ Set.mem_univ x)))

end

/-!
## The pointwise stabilizer has order dividing three

Fixing one further point leaves at most two points moved. Thus
the action on six points is free. An involution would move six
points, contrary to parity.
-/
section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X] {r : ℕ} {S : Little X r}
namespace PreservesLittle
variable (d : PreservesLittle G S) {A B C U : Set X} {x y z : X} {g : G} [Finite X]
include d
variable [FaithfulSMul G X]

theorem free (v : EvenAction G X) (b : B ∈ S.blocks) (m : x ∉ B)
    (s : ∀ z ∈ B, g • z = z) (p : g • x = x) : g = 1 := by
  by_contra l
  have a := d.partners b m p s
  have h := v.moves l
  have j := Set.ncard_add_ncard_compl (Function.fixedPoints (toPermHom G X g))
  rw [S.size] at j
  omega

theorem kernel [Finite G] (v : EvenAction G X) (b : B ∈ S.blocks) :
    Nat.card (fixingSubgroup G B) ∣ 3 := by
  let F := fixingSubgroup G B
  let Y := SubMulAction.ofFixingSubgroup G B
  have h (x : Y) : stabilizer F x = ⊥ := by
    apply bot_unique
    intro a m
    have u : a.val • x.val = x.val :=
      congrArg Subtype.val (mem_stabilizer_iff.mp m)
    exact Subgroup.mem_bot.mpr (Subtype.ext (d.free v b x.property
      ((mem_fixingSubgroup_iff G).mp a.property) u))
  have y : Nat.card Y = 6 := by
    change Nat.card (Bᶜ : Set X) = 6
    rw [Nat.card_coe_set_eq]
    have e := Set.ncard_add_ncard_compl B
    rw [S.card b,S.size] at e
    omega
  have k := Nat.card_congr (selfEquivOrbitsQuotientProd h)
  rw [Nat.card_prod,y] at k
  have o : ¬ 2 ∣ Nat.card F := by
    intro w
    obtain ⟨u,l⟩ := exists_prime_orderOf_dvd_card' (G := F) 2 w
    have p := (Subgroup.orderOf_coe u).trans l
    have f := (mem_fixingSubgroup_iff G).mp u.property
    have e : Function.fixedPoints (toPermHom G X u.val) = B := by
      apply Set.Subset.antisymm _ (fun z => f z)
      intro z m
      by_contra t
      rw [d.free v b t f m,orderOf_one] at p
      omega
    have a := v u.val p
    rw [e,Nat.card_coe_set_eq,S.card b,S.size] at a
    unfold Nat.ModEq at a
    omega
  have j : Nat.card F ∣ 2*3 := dvd_of_mul_left_eq _ k.symm
  exact (Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr o)).dvd_of_dvd_mul_left j

end PreservesLittle

end

/-!
## The order up to a divisor of three

Completing a determining set does not change its pointwise
stabilizer, so the kernel bound applies directly.
-/
section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X] {r : ℕ} {S : Little X r}
namespace PreservesLittle
variable (d : PreservesLittle G S) {A B C U : Set X} {x y z : X} {g : G} [Finite X]
include d
variable [FaithfulSMul G X] [Finite G]

theorem multiplier (v : EvenAction G X) (t : IsMultiplyPretransitive G X (r+4)) :
    ∃ k : ℕ, k ∣ 3 ∧ Nat.card G * Nat.factorial 7 = Nat.factorial (r+11) * k := by
  obtain ⟨A,_,a⟩ := Set.exists_subset_card_eq (s := Set.univ (α := X))
    (by rw [Set.ncard_univ,S.size]; omega : r+4 ≤ _)
  obtain ⟨x,b⟩ := (S.complete a).exists
  have q : fixingSubgroup G A = fixingSubgroup G (insert x A) := by
    ext g
    rw [mem_fixingSubgroup_iff,mem_fixingSubgroup_iff]
    constructor
    · intro f z m
      rcases m with (rfl|k)
      · exact S.last_fixed d a b f
      exact f z k
    exact fun h z m => h z (Or.inr m)
  refine ⟨Nat.card (fixingSubgroup G A),by rw [q]; exact d.kernel v b,?_⟩
  have j := t.index_of_fixingSubgroup_mul a
  rw [S.size,show r+11-(r+4) = 7 by omega] at j
  rw [←(fixingSubgroup G A).index_mul_card,mul_right_comm,j]

end PreservesLittle

end

/-!
## Eliminating the extra factor three

For both action sizes the falling factorial is 55 modulo 121.
A further factor three would force a Sylow eleven normalizer of
order 44, which does not divide 110.
-/
section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X] [Finite X] [Finite G] [FaithfulSMul G X]

theorem no_extra (s : Nat.card X ≤ 12) (q : Nat.card G ≡ 44 [MOD 121]) : False := by
  let P : Sylow 11 G := Classical.choice inferInstance
  have a := once P (by unfold Nat.ModEq at q; omega) (by unfold Nat.ModEq at q; omega)
  have b := normalizer_eleven s a
  have l := Nat.le_of_dvd (by decide : 0 < 110) b
  have j := card_dvd_of_le P.toSubgroup.le_normalizer
  rw [a] at j
  obtain ⟨u,t⟩ := j
  have e := (residue P).mul_right u
  rw [one_mul] at e
  have c := P.toSubgroup.normalizer.index_mul_card
  rw [t,mul_left_comm] at c
  rw [←c] at q
  rw [t] at l b
  unfold Nat.ModEq at e q
  rw [show u = 4 by omega] at b
  exact (by decide : ¬11*4 ∣ 110) b

theorem PreservesLittle.order {r : ℕ} {S : Little X r} (d : PreservesLittle G S)
    (v : EvenAction G X) (t : IsMultiplyPretransitive G X (r+4))
    (s : r ≤ 1) {n : ℕ} (u : n * Nat.factorial 7 = Nat.factorial (r+11))
    (q : n ≡ 55 [MOD 121]) : Nat.card G = n := by
  obtain ⟨k,w,h⟩ := d.multiplier v t
  rw [←u,mul_right_comm n] at h
  have c := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h
  rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ w with rfl | rfl
  · simpa using c
  exact (no_extra (by rw [S.size]; omega : Nat.card X ≤ 12)
    (by rw [c]; exact (q.mul_right 3).trans (by decide) : Nat.card G ≡ 44 [MOD 121])).elim

theorem PreservesLittle.eleven {S : Little X 0} (d : PreservesLittle G S)
    (v : EvenAction G X) (t : IsMultiplyPretransitive G X 4) : Eleven G X :=
  ⟨S.size,d.order v t (by decide) (by decide) (by decide),t⟩

end

end QIso.Supplement.Witt
