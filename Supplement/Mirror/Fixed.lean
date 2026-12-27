import Supplement.Pivot.Assemble
import Supplement.FixedPair.Field
import Supplement.RankOne.Long

/-!
# Two scalar coordinates over a small fixed field

With at most two nonzero fixed scalars, every fixed element
is a natural multiple of one. Subtracting the conjugate gives
the second coordinate without dividing by two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Mirror
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

open Parabolic Hyperbolic

def fixed (s : Shape K) : Subfield K where
  carrier := {x | s.σ x = x}
  zero_mem' := map_zero _
  one_mem' := map_one _
  add_mem' {x y} (a : s.σ x = x) (b : s.σ y = y) :=
    show s.σ (x+y) = x+y by rw [map_add,a,b]
  mul_mem' {x y} (a : s.σ x = x) (b : s.σ y = y) :=
    show s.σ (x*y) = x*y by rw [map_mul,a,b]
  neg_mem' {x} (a : s.σ x = x) := show s.σ (-x) = -x by rw [map_neg,a]
  inv_mem' {x} (a : s.σ x = x) := show s.σ x⁻¹ = x⁻¹ by rw [map_inv₀,a]

def Spans (a : K) := ∀ z : K, ∃ n m : ℕ, z = (n : K) + (m : K)*a

theorem prime (p : (Nat.card K).Prime) (a : K) : Spans a := by
  intro z
  obtain ⟨n,rfl⟩ := SmallDegree.prime_cast p z
  exact ⟨n,0,by rw [Nat.cast_zero,zero_mul,add_zero]⟩

variable [Finite K] {s : Shape K}

theorem cast (r : ¬ FixedPair.Enough s) (k : s.σ a = a) : ∃ n : ℕ, (n : K) = a := by
  have p : (Nat.card (fixed s)).Prime := by
    have i : 1 < Nat.card (fixed s) := Finite.one_lt_card
    have j : Nat.card (fixed s) ≤ Nat.card (LowPolar.fixedUnits s) + 1 := LowPolar.from_fixed s
    unfold FixedPair.Enough at r
    rcases (show Nat.card (fixed s) = 2 ∨ Nat.card (fixed s) = 3 by omega) with e|e <;>
      rw [e] <;> decide
  obtain ⟨n,t⟩ := SmallDegree.prime_cast p (⟨a,k⟩ : fixed s)
  exact ⟨n,by rw [←map_natCast (fixed s).subtype,t]; rfl⟩

theorem spans (r : ¬ FixedPair.Enough s) (n : s.σ a ≠ a) : Spans a := by
  intro z
  let c := (s.σ z - z) / (s.σ a - a)
  have k : s.σ c = c := by
    unfold c
    rw [map_div₀,map_sub,map_sub,s.invol,s.invol,←neg_sub (s.σ z),←neg_sub (s.σ a),
      neg_div_neg_eq]
  have t : s.σ (z-c*a) = z-c*a := by
    have h : c * (s.σ a-a) = s.σ z-z := div_mul_cancel₀ _ (sub_ne_zero.mpr n)
    rw [map_sub,map_mul,k]
    linear_combination -h
  obtain ⟨i,u⟩ := cast r t
  obtain ⟨j,v⟩ := cast r k
  exact ⟨i,j,by rw [u,v,sub_add_cancel]⟩

theorem multiples (r : ¬ FixedPair.Enough O.s) (n : a ≠ 0)
    (p : PolarPair.Admits O a) (b : K) (q : PolarPair.Admits O b) :
    ∃ i : ℕ, (i : K)*a = b := by
  have k : O.s.σ (b/a) = b/a := by
    rw [map_div₀,p.equation,q.equation,mul_div_mul_right _ _ (eta_ne O)]
  obtain ⟨i,u⟩ := cast r k
  exact ⟨i,by rw [u,div_mul_cancel₀ _ n]⟩

theorem scalar (r : ¬ FixedPair.Enough s) (u : Twisted s) :
    ∃ a, a ≠ (1 : K) ∧ s.σ a * a = 1 ∧ Spans a := by
  obtain ⟨x,h⟩ := FixedPair.square u
  have n : x ≠ 0 := fun e => h (by simp [e])
  have p := (map_ne_zero s.σ).mpr n
  let a := x / s.σ x
  have m : s.σ a ≠ a := by
    unfold a
    rw [map_div₀,s.invol]
    intro t
    have e := (div_eq_div_iff n p).mp t
    exact h (by rw [map_pow,sq,sq,e])
  refine ⟨a,fun e => m (by rw [e,map_one]),?_,spans r m⟩
  unfold a
  rw [map_div₀,s.invol,div_mul_div_cancel₀ n,div_self p]

omit [Finite K] in
theorem packed [Finite V] [Fintype K] (hi : PolarRange O) (P : Pair O)
    (r : ¬ FixedPair.Enough O.s) (u : Twisted O.s)
    (m : h ∈ Recognition.Derived O) (e : h P.u = P.u)
    (b : h^(Fintype.card K ^ 2) = h) : Pivot.Packed O P.u h := by
  obtain ⟨a,n,k⟩ := RankOne.partner_parameter P (Or.inl u)
  have s := RankOne.to_long k
  exact Pivot.pack hi (singular_u P) m e b s
    (multiples r ((map_ne_zero _).mpr n) s)

end QIso.Supplement.Mirror
