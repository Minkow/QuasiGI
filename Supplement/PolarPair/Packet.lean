import Supplement.PolarPair.Nonzero
import Supplement.Simplicity.Translations
import Supplement.SmallRank.Difference

/-!
# A translation conjugated at the opposite endpoint

The pivot can follow either one or two reserved positions.
In a split space one further pair supplies the two directions.
Store the central parameter there as well, including in
characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim Hyperbolic
variable {n : ℕ} (C : Chart O n) {i j : Fin n}

def site {r : ℕ} (m : r ≤ n) (k : Fin r) : Fin n := k.castLE m

theorem sites {r : ℕ} (m : r ≤ n) : Function.Injective (site m) :=
  fun _ _ e => Fin.ext (congrArg (fun i : Fin n => i.val) e)

theorem apart {r : ℕ} (m : r ≤ n) {a b : Fin r} (d : a ≠ b) : site m a ≠ site m b :=
  (sites m).ne d

structure Packet (C : Chart O n) (i : Fin n) where
  u : V
  v : V
  a : V ≃ₗ[K] V
  r : V ≃ₗ[K] V
  f : K
  e : K
  d : K
  seed : Seed O d
  a_mem : a ∈ Recognition.Derived O
  r_mem : r ∈ Recognition.Derived O
  fst : Slide O (E C i) u f a
  snd : Slide O (F C i) v e r
  paired : O.B u v ≠ 0
  span : ∀ U : Submodule K V, u ∈ U → v ∈ U → ∀ b, tail C b ∈ U
  branch : (∃ b c, u = tail C b ∧ v = tail C c ∧ ¬ Singular O v ∧ f ≠ 0) ∨
    (∃ j : Fin n, i.val < j.val ∧ u = E C j ∧ v = F C j ∧ f = 0 ∧ e = d)

open SmallRank (planePair reverse)

theorem packet [Finite V] [Finite K] (i : Fin n) (room : 7 ≤ finrank K V ∨ 1 < Nat.card (LowPolar.fixedUnits O.s))
    (extra : finrank K C.W = 0 → i.val + 1 < n)
    (few : finrank K C.W ≤ 2) (ani : Anisotropic C) : Nonempty (Packet C i) := by
  obtain ⟨d,y⟩ := seed O
  let P := planePair C i
  have clear (w : V) (h : O.B (E C i) w = 0) : O.B (reverse P).v w = 0 := by
    change O.B ((-O.s.η) • E C i) w = 0
    rw [O.B.scale_left,h,mul_zero]
  have q := singF C i
  by_cases z : 0 < finrank K C.W
  · obtain ⟨b,c,k,s⟩ := paired_parameters C few z ani
    obtain ⟨g,mg,f,hg⟩ := SmallRank.at_pair P room (E_tail C i b) (F_tail C i b)
    obtain ⟨r,mr,e,hr⟩ := SmallRank.at_pair (reverse P) room (F_tail C i c)
      (clear _ (E_tail C i c))
    have nb : b ≠ 0 := fun h => k (by rw [h,map_zero,O.B.zero_left])
    have nc : ¬ Singular O (tail C c) := fun h =>
      k (by rw [ani.off_tail c h,map_zero,O.B.zero_right])
    have f0 := tail_coefficient (x := E C i) ani nb q (by rw [EF,if_pos rfl]; exact neg_ne_zero.mpr (eta_ne O))
      (F_tail C _ _) hg mg
    exact ⟨⟨_,_,g,r,f,e,d,y,mg,mr,hg,hr,k,s,Or.inl ⟨b,c,rfl,rfl,nc,f0⟩⟩⟩
  letI : FiniteDimensional K C.W := Module.Finite.of_finite
  letI : Subsingleton C.W := finrank_zero_iff.mp (show finrank K C.W = 0 by omega)
  let j : Fin n := ⟨i.val+1,extra (by omega)⟩
  have ne : i ≠ j := fun e => (Nat.lt_succ_self i.val).ne (congrArg Fin.val e)
  obtain ⟨g,mg,hg⟩ := SmallRank.at_pair_short P room (singE C j) (EE C i j)
    (show O.B (F C i) (E C j) = 0 by rw [FE,if_neg ne])
  obtain ⟨r,mr,hr⟩ := SmallRank.at_pair_short (reverse P) room (singF C j) (FF C i j)
    (clear _ (by rw [EF,if_neg ne]))
  have ls : HasLong (Recognition.Derived O) O (F C i) d := by
    rcases room with h|h
    · exact Simplicity.long (.inl (by omega)) q y.good
    exact SmallRank.long (planePair C j) h q
      (show O.B (E C j) (F C i) = 0 by rw [EF,if_neg ne.symm]) (FF C j i) y.good
  obtain ⟨l,ml,t⟩ := ls
  have u := t.slide.mul hr.slide q (O.B.zero_right _) (FF C _ _)
  rw [zero_add,O.B.zero_left,mul_zero,add_zero,add_zero] at u
  refine ⟨⟨_,_,g,l*r,0,d,d,y,mg,(Recognition.Derived O).mul_mem ml mr,hg.slide,u,
    ?_,?_,Or.inr ⟨j,Nat.lt_succ_self _,rfl,rfl,rfl,rfl⟩⟩⟩
  · rw [EF,if_pos rfl]
    exact neg_ne_zero.mpr (eta_ne O)
  intro U _ _ c
  rw [Subsingleton.elim c 0,map_zero]
  exact U.zero_mem

namespace Packet
variable {C} (B : Packet C i)

def matrix := B.a * B.r * B.a⁻¹

theorem mem : B.matrix ∈ Recognition.Derived O :=
  (Recognition.Derived O).mul_mem ((Recognition.Derived O).mul_mem B.a_mem B.r_mem)
    ((Recognition.Derived O).inv_mem B.a_mem)

theorem iso : B.matrix ∈ fullGroup O := inside O B.mem

theorem slide : Slide O (B.a (F C i)) (B.a B.v) B.e B.matrix :=
  B.snd.conj (inside O B.a_mem)

end Packet
end QIso.Supplement.PolarPair
