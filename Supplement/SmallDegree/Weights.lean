import Supplement.SmallDegree.Labels
import Supplement.FullDegree.Visible

/-!
# Two bounds on translation orbits

Small orbits repeat the trivial character. A larger orbit forces
an annihilator of known dimension over a prime field. Its nonzero
members contribute complete levels to a single set of labels.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index

variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite K] [Finite V] {X : Type w} [MulAction (Recognition.Derived O) X] [Finite X]
open MulAction

theorem weighted (hi : 6 ≤ finrank K V) (a : ¬ Flat O ∨ (2 : K) ≠ 0)
    (k : (toPermHom (Recognition.Derived O) X).ker ≤ Subgroup.center (Recognition.Derived O))
    {r t : ℕ} (b : ∀ x : X, (stabilizer (group P) x).index ≤ r)
    (m : ∀ y : R, t ≤ Nat.card (Shell P.residual y)) :
    r*(t-1) ≤ (r-1)*Nat.card X := by
  letI := Implementer.finiteLinear K V
  obtain ⟨x,h⟩ := Index.moved (FullDegree.visible P (.inl (by omega))) k
  obtain ⟨Z,_,_,c,χ,n⟩ := Index.find (class_two P) x h
  obtain ⟨f,l,j,y,nz,v⟩ := vector P (.inl (by omega)) χ.val (constant P (.inl (by omega)) a _) c n
  have s := (m y).trans (shell_support P hi χ l j y nz v)
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right s 1)).trans (short_orbits c b)

theorem large_labels (hi : 6 ≤ finrank K V) (p : (Nat.card K).Prime) (x : X) {l : ℕ}
    (b : Nat.card K ^ l * width O < (stabilizer (group P) x).index) :
    ∃ L : Submodule K R, l+1 ≤ finrank K L ∧ ∃ S : Set R, Nat.card S ≤ Nat.card X ∧
      ∀ z ∈ L, z ≠ 0 → ∀ v : Shell P.residual z, v.val ∈ S := by
  let A := stabilizer (group P) x
  let L := annihilator P p A
  have t : l+1 ≤ finrank K L := by
    by_contra! h
    have r := b.trans_le (index_bound P p A)
    apply r.not_ge
    apply Nat.mul_le_mul_right
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L)]
    exact Nat.pow_le_pow_right Nat.card_pos (by omega)
  exact ⟨L,t,seen P X,capacity P X (by omega) p,fun _ h n =>
    saturated P X hi (included P p X x h) n⟩

end QIso.Supplement.SmallDegree
