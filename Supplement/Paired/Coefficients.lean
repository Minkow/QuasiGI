import Supplement.Paired.Directions

/-!
# Extending the readings to the generated subgroup

The value at the field unit recovers each coefficient. The product
and inverse identities then give an additive vector of coefficients
on every word.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Fusion
open Subgroup Multiplicative
universe v u
variable {G F : Type v} [Group G] [Field F] {I : Type u}

namespace Directions
variable (P : Directions I F G)

def Reads (g : G) (u : I → F) : Prop :=
  ∀ i t, ⁅P.x i t,g⁆ = P.z (t * u i)

variable {P} {g h : G} {a b : I → F}

theorem Reads.unique (p : P.Reads g a) (q : P.Reads g b) : a = b := by
  funext i
  simpa only [one_mul] using P.faithful ((p i 1).symm.trans (q i 1))

theorem Reads.mul (p : P.Reads g a) (q : P.Reads h b) (m : g ∈ P.group) :
    P.Reads (g*h) (a+b) := by
  intro i t
  rw [Pi.add_apply,mul_add]
  exact P.mul_right m (p i t) (q i t)

theorem Reads.inv (p : P.Reads g a) (m : g ∈ P.group) :
    P.Reads g⁻¹ (-a) := by
  intro i t
  rw [Pi.neg_apply,mul_neg]
  exact P.inv_right m (p i t)

variable (P)

theorem scalar (z : F) : P.Reads (P.z z) 0 := by
  intro i t
  rw [Pi.zero_apply,mul_zero,P.zero]
  exact (P.central i t (ofAdd z)).commutator_eq

theorem read_one : P.Reads 1 0 := by simpa only [P.zero] using P.scalar 0

theorem read_generator (j : I) (s : F) : P.Reads (P.x j s) (P.column j s) :=
  fun i t => P.bracket i j t s

theorem reads {g : G} (m : g ∈ P.group) : ∃ a, P.Reads g a := by
  induction m using closure_induction with
  | mem g h =>
    rcases h with ⟨z,rfl⟩ | ⟨i,t,rfl⟩
    · exact ⟨_,P.scalar z⟩
    exact ⟨_,P.read_generator i t⟩
  | one => exact ⟨_,P.read_one⟩
  | mul _ _ m _ p q =>
    obtain ⟨a,u⟩ := p
    obtain ⟨b,v⟩ := q
    exact ⟨_,u.mul v m⟩
  | inv _ m p =>
    obtain ⟨a,u⟩ := p
    exact ⟨_,u.inv m⟩

def coeff (g : P.group) := (P.reads g.property).choose

theorem spec (g : P.group) : P.Reads g.val (P.coeff g) := (P.reads g.property).choose_spec

def record : P.group →* Multiplicative (I → F) where
  toFun g := ofAdd (P.coeff g)
  map_one' := congrArg ofAdd ((P.spec 1).unique P.read_one)
  map_mul' g h := congrArg ofAdd ((P.spec (g*h)).unique
    ((P.spec g).mul (P.spec h) g.property))

end Directions

end QIso.Supplement.Fusion
