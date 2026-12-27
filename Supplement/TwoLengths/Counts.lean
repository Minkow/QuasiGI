import Supplement.TwoLengths.Dual

/-!
# At most twelve positive roots of either length

Keep the sign until the final injection into the two-square
encoding. The short positive roots inject into the long ones
by the integral dual map.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

abbrev Positive := {x : V // x.pos}
abbrev Long := {x : Positive // x.val.long}
abbrev Short := {x : Positive // ¬x.val.long}

namespace Long

def signed (x : Long × Bool) : V := if x.2 then x.1.val.val else -x.1.val.val

theorem valid (x : Long × Bool) : (signed x).long := by
  unfold signed
  split
  · exact x.1.property
  obtain ⟨a,b,c⟩ := x.1.property
  exact ⟨(V.signs _).trans a,dvd_neg.mpr b,dvd_neg.mpr c⟩

theorem inj : Function.Injective signed := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  by_cases e : i = j
  · subst j
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    cases i <;> simp only [signed,Bool.false_eq_true,if_false,if_true] at h
    · change V.mk _ _ _ _ = V.mk _ _ _ _ at h
      simpa only [V.mk.injEq,neg_inj,V.ext_iff] using h
    exact h
  have k : ∀ u v : Positive, -u.val ≠ v.val :=
    fun u v w => V.not_negative u.property (w.symm ▸ v.property.2)
  cases i <;> cases j
  · exact (e rfl).elim
  · exact (k x.val y.val h).elim
  · exact (k y.val x.val h.symm).elim
  exact (e rfl).elim

def code (x : Long × Bool) := TwoSquares.encode (signed x).axes (valid x).shell

theorem injective : Function.Injective code := by
  intro x y e
  have b := congrArg TwoSquares.decode e
  unfold code at b
  rw [TwoSquares.recover,TwoSquares.recover] at b
  exact inj (V.axes_inj (valid x) (valid y) b)

instance finite : Finite Long :=
  Finite.of_injective (fun x : Long => code (x,true))
    fun _ _ h => (Prod.mk.inj (injective h)).1

theorem bound : Nat.card Long ≤ 12 := by
  have h := Nat.card_le_card_of_injective _ injective
  rw [Nat.card_prod,TwoSquares.size,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool] at h
  omega

end Long

namespace Short

def dual (x : Short) : Long :=
  let a := x.val.property.1.resolve_right x.property
  ⟨⟨x.val.val.dual,Or.inr a.dual,x.val.property.2.dual⟩,a.dual⟩

theorem inj : Function.Injective dual := by
  intro x y e
  apply Subtype.ext
  apply Subtype.ext
  exact V.dual_inj (congrArg (fun a : Long => a.val.val) e)

instance finite : Finite Short := Finite.of_injective _ inj

theorem bound : Nat.card Short ≤ 12 := (Nat.card_le_card_of_injective _ inj).trans Long.bound

end Short

instance finite : Finite Positive := by
  let f : Long ⊕ Short → Positive := Sum.elim Subtype.val Subtype.val
  apply Finite.of_surjective f
  intro x
  by_cases a : x.val.long
  · exact ⟨.inl ⟨x,a⟩,rfl⟩
  exact ⟨.inr ⟨x,a⟩,rfl⟩

instance positiveFintype : Fintype Positive := Fintype.ofFinite _

end QIso.Supplement.TwoLengths
