import Supplement.Unital.Cyclic

/-!
# A root group regular on the finite chart

The first image and the two coordinates of an affine stabilizer
give a unique expression for each group element. The action need
not be supplied as a faithful action.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Supplement
open Equiv Perm Subgroup MulAction
universe v
variable {G X A : Type v} [Group G] [Zero X] [Group A]

structure RootAction (G X A : Type v) [Group G] [Zero X] [Group A] where
  act : G →* Perm (Option X)
  roots : Subgroup G
  u : X → G
  d : A →* G
  w : G
  range_u : ∀ g, g ∈ roots ↔ ∃ x, u x = g
  top : ∀ x, act (u x) none = none
  origin : ∀ x, act (u x) (some 0) = some x
  exchange : act w none = some 0
  pair : ∀ g, act g none = none ∧ act g (some 0) = some 0 ↔ ∃ a, d a = g
  faithful : Function.Injective d
  normalizes : ∀ a x, d a * u x * (d a)⁻¹ ∈ roots

namespace RootAction
variable (R : RootAction G X A)

theorem mem (x : X) : R.u x ∈ R.roots := (R.range_u _).mpr ⟨x,rfl⟩

theorem injective : Function.Injective R.u := by
  intro x y e
  exact Option.some.inj (by rw [←R.origin,e,R.origin])

theorem fixes (a : A) : R.act (R.d a) none = none ∧ R.act (R.d a) (some 0) = some 0 :=
  (R.pair _).mpr ⟨a,rfl⟩

theorem affine {g : G} (h : R.act g none = none) : ∃ x a, R.u x * R.d a = g := by
  have n : R.act g (some 0) ≠ none := fun b =>
    Option.some_ne_none _ ((R.act g).injective (b.trans h.symm))
  obtain ⟨x,e⟩ := Option.ne_none_iff_exists.mp n
  have p : R.act ((R.u x)⁻¹ * g) none = none ∧
      R.act ((R.u x)⁻¹ * g) (some 0) = some 0 := by
    rw [map_mul,map_inv,mul_apply,mul_apply,h,←e]
    exact ⟨by simpa only [R.top] using inv_apply_self (R.act (R.u x)) none,
      by rw [←R.origin,inv_apply_self]⟩
  obtain ⟨a,t⟩ := (R.pair _).mp p
  exact ⟨x,a,by rw [t,mul_inv_cancel_left]⟩

def send : Option X → G
  | none => 1
  | some x => R.u x * R.w

theorem reaches (x : Option X) : R.act (R.send x) none = x := by
  cases x <;> simp [send,R.exchange,R.origin]

def word (p : Option X × X × A) := R.send p.1 * (R.u p.2.1 * R.d p.2.2)

theorem bijective : Function.Bijective R.word := by
  constructor
  · rintro ⟨x,u,a⟩ ⟨y,v,b⟩ h
    change R.send x * (R.u u * R.d a) = R.send y * (R.u v * R.d b) at h
    have e := congrArg (fun g => R.act g none) h
    simp only [map_mul,mul_apply,(R.fixes _).1,R.top,R.reaches] at e
    subst y
    have f := mul_left_cancel h
    have k := congrArg (fun g => R.act g (some 0)) f
    simp only [map_mul,mul_apply,(R.fixes _).2,R.origin,Option.some.injEq] at k
    subst v
    rw [R.faithful (mul_left_cancel f)]
  intro g
  let x := R.act g none
  have n : R.act ((R.send x)⁻¹*g) none = none := by
    rw [map_mul,map_inv,mul_apply,show R.act g none = x from rfl]
    simpa only [R.reaches] using inv_apply_self (R.act (R.send x)) none
  obtain ⟨u,a,e⟩ := R.affine n
  exact ⟨(x,u,a),by simp [word,e]⟩

theorem roots_order : Nat.card R.roots = Nat.card X := by
  let f (x : X) : R.roots := ⟨_,R.mem x⟩
  have b : Function.Bijective f := by
    refine ⟨fun _ _ e => R.injective (congrArg Subtype.val e),fun ⟨g,m⟩ => ?_⟩
    obtain ⟨x,rfl⟩ := (R.range_u _).mp m
    exact ⟨x,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f b)).symm

include R in
theorem order [Finite X] : Nat.card G =
    (Nat.card X + 1) * (Nat.card X * Nat.card A) := by
  letI := Fintype.ofFinite X
  rw [←Nat.card_congr (Equiv.ofBijective _ R.bijective),Nat.card_prod,Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

end RootAction

end QIso.Supplement
