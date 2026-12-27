import Supplement.Index.Support

/-!
# Counting characters that detect a specified subgroup

In each orbit only a fraction at most (q−1)/q of the characters
can be nontrivial on the image of a group of order q. The map to
the acting group need not be injective.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Shears
open Equiv Subgroup MulAction Index
universe v w u t z

variable {G : Type v} [Group G] {J : Type u} [Group J] {Z : Type t} [CommGroup Z]

def annihilator (Z : Type t) [CommGroup Z] (P : Subgroup G) : Subgroup (G →* Z) where
  carrier := {χ | P ≤ χ.ker}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b h k x m
    change a x * b x = 1
    rw [MonoidHom.mem_ker.mp (h m),MonoidHom.mem_ker.mp (k m),one_mul]
  inv_mem' := by
    intro a h x m
    change (a x)⁻¹ = 1
    rw [MonoidHom.mem_ker.mp (h m),inv_one]

variable [Finite G] [Finite J] [Finite Z]
attribute [local instance] Index.finiteHom

theorem labelling (c : PrimeLine Z) (J : Type u) [Group J] [Finite J] :
    Nat.card (J →* Z) ≤ Nat.card J := by
  let f : (J →* Z) → Characters Z (⊥ : Subgroup J) := fun χ => ⟨χ,bot_le⟩
  exact (Nat.card_le_card_of_injective f (fun _ _ h => congrArg Subtype.val h)).trans
    ((character_count c ⊥).trans_eq index_bot)

theorem fraction (c : PrimeLine Z) (P : Subgroup G) (j : J →* G) :
    Nat.card J * Nat.card {χ : Characters Z P // χ.val.comp j ≠ 1} ≤
      (Nat.card J - 1) * P.index := by
  let H := annihilator Z P
  let R : H →* (J →* Z) := MonoidHom.mk' (fun χ => χ.val.comp j) (fun _ _ => rfl)
  have f : R.ker.index ≤ Nat.card J := by
    rw [index_ker]
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (labelling c J)
  have b : Nat.card H ≤ Nat.card J * Nat.card R.ker :=
    (R.ker.index_mul_card.symm.le).trans (Nat.mul_le_mul_right _ f)
  have e : Nat.card R.ker + Nat.card {χ : Characters Z P // χ.val.comp j ≠ 1} = Nat.card H :=
    (Nat.card_sum.symm.trans (Nat.card_congr (Equiv.sumCompl (fun χ : H => χ ∈ R.ker))))
  apply le_trans _ (Nat.mul_le_mul_left (Nat.card J - 1)
    (show Nat.card H ≤ P.index from character_count c P))
  rw [Nat.sub_mul,one_mul]
  have h := congrArg (Nat.card J * ·) e
  simp only [Nat.mul_add] at h
  omega

abbrev Visible (j : J →* G) (X : Type w) [MulAction G X] (Z : Type t) [CommGroup Z] :=
  {χ : Support G X Z // χ.val.comp j ≠ 1}

/-- Count labels once per orbit of B, even if several orbits of G
occur there. The cost r is charged only at representatives carrying
a visible character. -/
theorem visible_sum {B : Type z} [Group B] [Finite B] {r : ℕ}
    (c : PrimeLine Z) (j : J →* G) (X : Type w) [MulAction G X] [MulAction B X] [Finite X]
    (transport : ∀ {x y : X} (χ : G →* Z), stabilizer G x ≤ χ.ker →
      y ∈ orbit B x → stabilizer G y ≤ χ.ker)
    (cost : ∀ (x : X) (χ : G →* Z), stabilizer G x ≤ χ.ker → χ.comp j ≠ 1 →
      r * (stabilizer G x).index ≤ (stabilizer B x).index) :
    r * Nat.card J * Nat.card (Visible j X Z) ≤ (Nat.card J - 1) * Nat.card X := by
  let F (w : orbitRel.Quotient B X) :=
    {χ : Characters Z (stabilizer G w.out) // χ.val.comp j ≠ 1}
  let t : (Σ w, F w) → Visible j X Z := fun g =>
    ⟨⟨g.2.val.val,g.1.out,g.2.val.property⟩,g.2.property⟩
  have onto : Function.Surjective t := by
    rintro ⟨⟨χ,y,h⟩,n⟩
    let z : orbitRel.Quotient B X := Quotient.mk _ y
    have m : z.out ∈ orbit B y := orbitRel_apply.mp (Quotient.exact (Quotient.out_eq z))
    exact ⟨⟨z,⟨χ,transport χ h m⟩,n⟩,rfl⟩
  letI := Fintype.ofFinite (orbitRel.Quotient B X)
  apply (Nat.mul_le_mul_left _ (Nat.card_le_card_of_surjective t onto)).trans
  rw [Nat.card_congr (selfEquivSigmaOrbits B X),Nat.card_sigma,Nat.card_sigma,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [Nat.card_congr (orbitEquivQuotientStabilizer B w.out),←Subgroup.index_eq_card]
  cases isEmpty_or_nonempty (F w) with
  | inl _ => simp
  | inr h =>
    obtain ⟨⟨⟨χ,h⟩,n⟩⟩ := h
    rw [mul_assoc]
    apply (Nat.mul_le_mul_left r (fraction c (stabilizer G w.out) j)).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (cost w.out χ h n)

theorem visible_bound (c : PrimeLine Z) (j : J →* G) (X : Type w) [MulAction G X] [Finite X] :
    Nat.card J * Nat.card (Visible j X Z) ≤ (Nat.card J - 1) * Nat.card X := by
  simpa only [one_mul] using visible_sum (B := G) (r := 1) c j X
    (fun χ h m => supported_at χ h m) (fun _ _ _ _ => (one_mul _).le)

end QIso.Supplement.Shears
