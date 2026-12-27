import Supplement.Ree.Labels
import Supplement.SmallDegree.Prime

/-!
# At least q(q−1) points in any faithful permutation action

Choose a moved point for one central element. A separating
linear functional on the plane vanishes on its stabilizer.
Conjugation transports this condition to another point for
each of the distinct characters.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

open MulAction
abbrev Values := Multiplicative (ZMod 3)

theorem separate {V : Type v} [AddCommGroup V] [Module (ZMod 3) V]
    (P : Subgroup (Multiplicative V)) (u : V) (n : Multiplicative.ofAdd u ∉ P) :
    ∃ χ : Multiplicative V →* Values, χ (Multiplicative.ofAdd u) ≠ 1 ∧ P ≤ χ.ker := by
  let L := (Subgroup.toAddSubgroup' P).toZModSubmodule 3
  have h : u ∉ L := n
  obtain ⟨f,b,t⟩ := L.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨AddMonoidHom.toMultiplicative f.toAddMonoidHom,b,?_⟩
  intro z m
  have k := Submodule.mem_map_of_mem (f := f) (show z.toAdd ∈ L from m)
  rw [t,Submodule.mem_bot] at k
  exact k

universe w
variable {X : Type w} (ρ : group S →* Perm X)

def planeAction : MulAction (Plane K) X := MulAction.compHom X (ρ.comp (embed S))

theorem transfer {x : X} {χ : Plane K →* Values}
    (k : ∀ p, ρ (embed S p) x = x → χ p = 1) (a : Kˣ) (t : K) :
    ∃ y : X, ∀ p, ρ (embed S p) y = y → χ (move S a t p) = 1 := by
  let g := S.chart.D a * S.chart.U (t,0,0)
  refine ⟨(ρ g)⁻¹ x,fun p e => k _ ?_⟩
  rw [conjugate,MulAut.conj_apply,map_mul,map_mul,map_inv,mul_apply,mul_apply]
  change ρ g (ρ (embed S p) ((ρ g)⁻¹ x)) = x
  rw [e,apply_inv_self]

theorem degree [Finite K] [Finite X] (i : Function.Injective ρ) :
    (Nat.card K - 1)*Nat.card K ≤ Nat.card X := by
  letI := planeAction S ρ
  have l : ∃ x : X, ρ (embed S (cell 0 1)) x ≠ x := by
    by_contra! h
    have j : ρ (embed S (cell 0 1)) = 1 := Equiv.ext h
    have e := i (j.trans (map_one ρ).symm)
    rw [embed_cell,←plane_zero S] at e
    exact one_ne_zero (plane_injective S e).2
  obtain ⟨x,n⟩ := l
  letI := SmallIndex.prime 3 K (K × K)
  letI : Finite (Plane K →* Values) := Index.finiteHom
  obtain ⟨χ,b,r⟩ := separate (stabilizer (Plane K) x) (0,1) (fun h => n h)
  let z (p : Kˣ × K) : Index.Support (Plane K) X Values :=
    ⟨χ.comp (move S p.1 p.2),transfer S ρ (x := x) (χ := χ) (fun _ h => r h) p.1 p.2⟩
  have j : Function.Injective z := fun _ _ h => detect S χ b (congrArg Subtype.val h)
  have y : Index.PrimeLine Values := SmallDegree.prime_line (K := ZMod 3)
    (by rw [Nat.card_eq_fintype_card,ZMod.card]; exact Nat.prime_three)
  rw [←Nat.card_units,←Nat.card_prod]
  exact (Nat.card_le_card_of_injective z j).trans (Index.support_bound (Plane K) X y)

end QIso.Supplement.Ree
