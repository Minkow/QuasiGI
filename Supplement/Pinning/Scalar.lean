import Supplement.Pinning.Coordinate
import Supplement.Fork.Scale

/-!
# Adjacent conjugations are linear even in characteristic two

If a field map and its sum with the identity are both scalar
multiples of field automorphisms (zero allowed), they obey two
quadratic identities. Their difference, after clearing the scalar,
is a square. This avoids division by two or a lower bound on field size.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace LocalData
variable (D : LocalData P K G)

variable [Fintype I] [Finite K] {i j : I} (e : P.Edge i j)

theorem quadratic (a x : K) :
    D.entryAt e a (x*x) * D.entryAt e a 1 = D.entryAt e a x * D.entryAt e a x := by
  by_cases k : a = 0
  · simp [k,D.entry_zero]
  let b := Units.mk0 a k
  obtain ⟨p,h⟩ := CharP.exists K
  letI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  letI := ZMod.algebra K p
  obtain ⟨m,n⟩ := D.neighbors e b⁻¹
  obtain ⟨c,σ,s⟩ := (D.R j).opposed p m n
  have f (t : K) : D.entryAt e a t = c*σ t :=
    (D.R j).inj ((D.scale_entry e b t).symm.trans (s t))
  rw [f,f,f,map_one,map_mul]
  ring

omit [Finite K] in
private theorem rigidity {u v c t : K} (p : u*c = v*v)
    (q : (u+t*t)*(c+1) = (v+t)*(v+t)) : v = c*t := by
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linear_combination c*q - (1+c)*p

theorem linear_entry (a x : K) : D.entryAt e a x = D.entryAt e a 1 * x := by
  have q := D.quadratic e (a+1) x
  simp only [D.entry_add,D.entry_one] at q
  exact rigidity (D.quadratic e a x) q

def edgeMap : K →+* K where
  toFun a := D.entryAt e a 1
  map_zero' := D.entry_zero e 1
  map_one' := D.entry_one e 1
  map_add' _ _ := D.entry_add e _ _ _
  map_mul' a b := by
    by_cases u : a = 0
    · simp [u,D.entry_zero]
    by_cases v : b = 0
    · simp [v,D.entry_zero]
    exact (D.entry_compose e (Units.mk0 a u) (Units.mk0 b v) 1).trans
      (D.linear_entry e a (D.entryAt e b 1))

def edgeEquiv : K ≃+* K :=
  RingEquiv.ofBijective (D.edgeMap e) (Finite.injective_iff_bijective.mp (D.edgeMap e).injective)

theorem edge_scalar (a : Kˣ) (t : K) :
    MulAut.conj ((D.R i).scale a⁻¹) ((D.R j).X t) =
      (D.R j).X (D.edgeEquiv e a * t) := by
  rw [D.scale_entry e,D.linear_entry]
  rfl

theorem shift (a t : K) :
    ⁅(D.R i).X a,(D.R j).X t⁆ = ⁅(D.R i).X 1,(D.R j).X (D.edgeEquiv e a * t)⁆ := by
  rw [←D.coordinate e,←D.coordinate e 1,D.entry_one,D.linear_entry]
  rfl

theorem inverse_edge (a : K) : D.edgeEquiv (P.edge_symm e) (D.edgeEquiv e a) = a := by
  have h := D.shift e a 1
  rw [mul_one] at h
  have k := congrArg Inv.inv h
  rw [commutatorElement_inv,commutatorElement_inv,D.shift (P.edge_symm e) (D.edgeEquiv e a),
    mul_one,←D.coordinate (P.edge_symm e) 1,←D.coordinate (P.edge_symm e) 1,
    D.entry_one,D.entry_one] at k
  exact (D.R i).inj ((MulAut.conj (D.R j).s).injective k.symm)

end LocalData

end QIso.Supplement.SimplyLaced
