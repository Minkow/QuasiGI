import Supplement.PolarPair.Nonzero
import Supplement.Simplicity.Translations

/-!
# A translation conjugated at the opposite endpoint

Only one hyperbolic pair is needed after the two reserved positions
when the anisotropic space is nonzero. In a split space a fourth
pair supplies the two directions. Store the central parameter there
as well, including in characteristic two.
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

structure Packet (C : Chart O n) (m : 3 ≤ n) where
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
  fst : Slide O (E C (site m 2)) u f a
  snd : Slide O (F C (site m 2)) v e r
  paired : O.B u v ≠ 0
  span : ∀ U : Submodule K V, u ∈ U → v ∈ U → ∀ b, tail C b ∈ U
  branch : (∃ b c, u = tail C b ∧ v = tail C c ∧ ¬ Singular O v ∧ f ≠ 0) ∨
    (∃ j : Fin n, 3 ≤ j.val ∧ u = E C j ∧ v = F C j ∧ f = 0 ∧ e = d)

theorem packet [Finite V] [Finite K] (m : 3 ≤ n) (hi : 7 ≤ finrank K V)
    (few : finrank K C.W ≤ 2) (ani : Anisotropic C) : Nonempty (Packet C m) := by
  obtain ⟨d,y⟩ := seed O
  have p := singE C (site m 2)
  have q := singF C (site m 2)
  by_cases z : 0 < finrank K C.W
  · obtain ⟨b,c,k,s⟩ := paired_parameters C few z ani
    obtain ⟨g,mg,f,hg⟩ := residual_slide hi p (E_tail C _ b)
    obtain ⟨r,mr,e,hr⟩ := residual_slide hi q (F_tail C _ c)
    have nb : b ≠ 0 := fun h => k (by rw [h,map_zero,O.B.zero_left])
    have nc : ¬ Singular O (tail C c) := fun h =>
      k (by rw [ani.off_tail c h,map_zero,O.B.zero_right])
    have f0 := tail_coefficient ani nb q (by rw [EF,if_pos rfl]; exact neg_ne_zero.mpr (eta_ne O))
      (F_tail C _ _) hg mg
    exact ⟨⟨_,_,g,r,f,e,d,y,mg,mr,hg,hr,k,s,Or.inl ⟨b,c,rfl,rfl,nc,f0⟩⟩⟩
  letI : FiniteDimensional K C.W := Module.Finite.of_finite
  letI : Subsingleton C.W := finrank_zero_iff.mp (show finrank K C.W = 0 by omega)
  let j : Fin n := ⟨3,by have := C.rank; omega⟩
  obtain ⟨g,mg,hg⟩ := short_derived hi p (singE C j) (EE _ _ _)
  obtain ⟨r,mr,hr⟩ := short_derived hi q (singF C j) (FF _ _ _)
  obtain ⟨l,ml,t⟩ := Simplicity.long hi q y.good
  have u := t.slide.mul hr.slide q (O.B.zero_right _) (FF C _ _)
  rw [zero_add,O.B.zero_left,mul_zero,add_zero,add_zero] at u
  refine ⟨⟨_,_,g,l*r,0,d,d,y,mg,(Recognition.Derived O).mul_mem ml mr,hg.slide,u,
    ?_,?_,Or.inr ⟨j,le_rfl,rfl,rfl,rfl,rfl⟩⟩⟩
  · rw [EF,if_pos rfl]
    exact neg_ne_zero.mpr (eta_ne O)
  intro U _ _ c
  rw [Subsingleton.elim c 0,map_zero]
  exact U.zero_mem

namespace Packet
variable {C} {m : 3 ≤ n} (B : Packet C m)

def matrix := B.a * B.r * B.a⁻¹

theorem mem : B.matrix ∈ Recognition.Derived O :=
  (Recognition.Derived O).mul_mem ((Recognition.Derived O).mul_mem B.a_mem B.r_mem)
    ((Recognition.Derived O).inv_mem B.a_mem)

theorem iso : B.matrix ∈ fullGroup O := inside O B.mem

theorem slide : Slide O (B.a (F C (site m 2))) (B.a B.v) B.e B.matrix :=
  B.snd.conj (inside O B.a_mem)

end Packet
end QIso.Supplement.PolarPair
