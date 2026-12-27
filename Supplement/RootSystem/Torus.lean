import Supplement.RootSystem.Scalars

/-!
# No diagonal of order equal to the characteristic

A diagonal of order dividing p has multiplier one at
every simple group, since the field has characteristic p.
The simple groups determine the inner automorphism.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.RootSystem
open Hexagon Subgroup SimplyLaced Panels
universe u v w
variable {I : Type u} {R : Type w} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G}

section Single
variable {L : Type v} [Field L] {X : Axis L G} {g : G} {a : Lˣ}

theorem action_pow (m : Weight X g a) (n : ℕ) :
    MulAut.conj (g^n) (X.X 1) = X.X ((a:L)^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,map_one]; rfl
  | succ n ih => rw [pow_succ',map_mul,MulAut.mul_apply,ih,m.pos,pow_succ']

theorem trivial_multiplier (m : Weight X g a) (p : ℕ) [CharP L p] [Fact p.Prime]
    (h : g^p = 1) : a = 1 := by
  have b := action_pow m p
  rw [h,map_one] at b
  have c : (a:L)^p = 1 := X.inj b.symm
  have d : ((a:L)-1)^p = 0 := by rw [sub_pow_char,c,one_pow,sub_self]
  apply Units.ext
  apply sub_eq_zero.mp
  exact of_not_not fun e => pow_ne_zero _ e d

end Single

variable [IsSimpleGroup G] [∀ i, Finite (K i)]

theorem exact_one (i : I) (p : ℕ) [∀ i, CharP (K i) p] {g : G} (a : g ∈ torus P)
    (h : g^p = 1) : g = 1 := by
  letI : Fact p.Prime := ⟨CharP.char_is_prime (K i) p⟩
  have na : Diagonal.Nonabelian G :=
    ⟨(P.axis i).X 1,(P.axis i).Y 1,fun e => (P.axis i).opposed_distinct e⟩
  have k : MulAut.conj g = MulAut.conj (1:G) := by
    apply P.determined (negative_fixed a) (fun _ => move_one _)
    intro j t
    obtain ⟨b,m⟩ := multiplier a j
    rw [m.pos,trivial_multiplier m p h,Units.val_one,one_mul,map_one]
    rfl
  exact Diagonal.unique_inner na fun x => DFunLike.congr_fun k x

theorem coprime [Finite G] (P : Frame I K G) (i : I) (p : ℕ) [∀ i, CharP (K i) p] :
    p.Coprime (Nat.card (torus P)) := by
  have prime := CharP.char_is_prime (K i) p
  letI : Fact p.Prime := ⟨prime⟩
  apply prime.coprime_iff_not_dvd.mpr
  intro h
  obtain ⟨u,e⟩ := exists_prime_orderOf_dvd_card' p h
  have s : u.val ^ p = 1 := by
    rw [←e]
    exact congrArg Subtype.val (pow_orderOf_eq_one u)
  have q : u = 1 := Subtype.ext (exact_one i p u.property s)
  rw [q,orderOf_one] at e
  exact prime.ne_one e.symm

end QIso.Supplement.RootSystem
