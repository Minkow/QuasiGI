import Supplement.MinusSix.Normalizer

/-!
# Recovering a cyclic difference

Take the discrete differences at steps two and one. Their
composition sends the chosen vector to five times a single edge.
The translates of that edge span the residual space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.MinusSix
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w z u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

def seed (K : Type v) [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    (p : I → V) : V := (2 : K) • (p 0-p 3) + (p 2-p 1)

variable {p : I → P.part.rest}

theorem differences (k : Acts p h (fun i => i+1)) :
    ((seed K p).val - (h*h) (seed K p).val) -
      h ((seed K p).val - (h*h) (seed K p).val) = (5 : K) • (p 0-p 1).val := by
  have m (i j : I) : h (p i-p j).val = (p (i+1)-p (j+1)).val := k i j
  simp only [seed,Submodule.coe_add,Submodule.coe_smul,LinearEquiv.mul_apply,
    map_add,map_sub,map_smul,m,zero_add,
    show (1 : I)+1 = 2 by decide,show (2 : I)+1 = 3 by decide,
    show (3 : I)+1 = 4 by decide,show (4 : I)+1 = 0 by decide]
  simp only [Submodule.coe_sub,two_smul,show (5 : K) = 1 + 2 + 2 by norm_num,add_smul,one_smul]
  abel

theorem propagation (k : Acts p h (fun i => i+1)) (i : h ∈ fullGroup O)
    (u : h P.u = P.u) (b : h ∈ H)
    (e : (p 0-p 1).val ∈ growth H (singular_u P)) (j : I) :
    p j-p 0 ∈ (growth H (singular_u P)).comap P.part.rest.subtype := by
  suffices y : ∀ n : ℕ, (p n-p 0).val ∈ growth H (singular_u P) by
    have q := y j.val
    rw [ZMod.natCast_zmod_val] at q
    exact q
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero,sub_self,Submodule.coe_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    have w := grow_move ih b i u
    rw [k] at w
    dsimp only at w
    rw [zero_add] at w
    have l := (growth H (singular_u P)).sub_mem w e
    rwa [←Submodule.coe_sub,sub_sub_sub_cancel_right,←Nat.cast_succ] at l

theorem recover (t : Simplex P.residual p a) (r : Ordinary O) (s : Small K)
    (n : a ≠ 0) (d : finrank K P.part.rest = 4)
    (l : Acts p h (fun i => i+1)) (i : h ∈ fullGroup O) (u : h P.u = P.u) (b : h ∈ H)
    (k : HasSlide H O P.u ((5 : K) • (p 0-p 1).val)) :
    ∀ z, O.B P.u z = 0 → z ∈ growth H (singular_u P) := by
  have y := Pivot.prime s.prime (singular_u P) (by rw [O.B.scale,left,mul_zero]) k
  rw [Submodule.smul_mem_iff _ s.five] at y
  apply Mirror.span P (own _ _)
  exact fun w => t.all (r.restrict P) s n d (propagation l i u b y) w

end QIso.Supplement.MinusSix
