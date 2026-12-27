import Supplement.MixedPair.Cartan

/-!
# Primitive multipliers with no small odd exception

In the split case use exponents (1,2,1,1) on the four
coroots. In the extension case only the last two coroots are
used. Their norm supplies the long multiplier, including
when the long field has order two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.MixedPair
open Hexagon Subgroup SimplyLaced
universe v
variable {F K G : Type v} [Field F] [Field K] [Group G]

namespace Axes

theorem inverse_generator {a : Fˣ} (g : ∀ z, z ∈ Submonoid.powers a) :
    ∀ z, z ∈ Submonoid.powers a⁻¹ := by
  intro z
  obtain ⟨m,l⟩ := (Submonoid.mem_powers_iff _ a).mp (g z⁻¹)
  exact (Submonoid.mem_powers_iff _ _).mpr ⟨m,by rw [inv_pow,l,inv_inv]⟩

theorem generator_ne_one [Nontrivial Fˣ] {a : Fˣ} (g : ∀ z, z ∈ Submonoid.powers a) :
    a ≠ 1 := by
  rintro rfl
  obtain ⟨x,n⟩ := exists_ne (1 : Fˣ)
  obtain ⟨i,m⟩ := (Submonoid.mem_powers_iff _ _).mp (g x)
  exact n (m.symm.trans (one_pow i))

theorem Split.pair [Finite F] [Nontrivial Fˣ] {S : Axes F F G}
    (h : S.Split) (r : S.Rotation) : ∃ x y : G, closure {x,y} = ⊤ := by
  obtain ⟨a,g⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  have b := generator_ne_one g
  have c : S.Cartan id (fun x => x^2) := h
  let f := S.A.scale a * S.B.scale (a^2)
  let k := S.C.scale a * S.D.scale a
  have l := (c.one a).mul (c.two (a^2))
  have u := (c.three a).mul (c.four a)
  have w : S.Labels (f*k) 1 a a⁻¹ a := by
    change S.Labels (S.A.scale a * S.B.scale (a^2) * (S.C.scale a * S.D.scale a)) _ _ _ _
    convert l.mul u using 1 <;> dsimp <;> group
  have x := (S.centralA a).mul (S.centralB (a^2))
  have y := (S.centralC a).mul (S.centralD a)
  have fp : f^Nat.card F = f := constant (S.centralB _) (c.one _).diagonal
    (scalar_period _ _) (scalar_period _ _)
  have kp : k^Nat.card F = k := constant (S.centralD _) (c.three _).diagonal
    (scalar_period _ _) (scalar_period _ _)
  exact c.stable.criterion r w (x.mul y)
    ⟨Nat.card F,constant y l.diagonal fp kp,upper_period (K := F) _⟩
    g (inv_ne_one.mpr b) g b

theorem Twisted.pair [Algebra F K] [Finite K] [Nontrivial Kˣ] {S : Axes F K G}
    (h : S.Twisted) (r : S.Rotation) : ∃ x y : G, closure {x,y} = ⊤ := by
  obtain ⟨a,g⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  have b := generator_ne_one g
  have c : S.Cartan (Units.map (algebraMap F K).toMonoidHom) (Hexagon.norm F) := h
  have w : S.Labels (S.C.scale a * S.D.scale a) 1 (Hexagon.norm F a)⁻¹ a a := by
    convert (c.three a).mul (c.four a) using 1 <;> group
  exact c.stable.criterion r w ((S.centralC a).mul (S.centralD a))
    ⟨Nat.card K,constant (S.centralD a) (c.three a).diagonal
      (scalar_period _ _) (scalar_period _ _),upper_period _⟩
    (inverse_generator (norm_generator g)) b g b

end Axes

end QIso.Supplement.MixedPair
