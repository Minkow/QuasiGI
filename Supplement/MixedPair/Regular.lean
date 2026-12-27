import Supplement.MixedPair.Extraction

/-!
# Recovering the two positive end groups

Use the product of a diagonal and the first end element as
one generator. The second is the last end element times the
rotation. The first inward group may have order two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.MixedPair
open Hexagon Subgroup SimplyLaced
universe v
variable {F K G : Type v} [Field F] [Field K] [Group G]

theorem separate {t x : G} {m : ℕ} (a : t^m = t) (b : x^m = 1)
    (c : Commute t x) {H : Subgroup G} (h : t*x ∈ H) : t ∈ H ∧ x ∈ H := by
  have e := H.pow_mem h m
  rw [c.mul_pow,a,b,mul_one] at e
  exact ⟨e,(H.mul_mem_cancel_left e).mp h⟩

namespace Axes
variable (S : Axes F K G)

structure Regular (t : G) : Prop where
  first : Commute t (S.A.X 1)
  spreadsB : Spreads S.B.pos t
  movesC : Moves S.C.pos t
  spreadsD : Spreads S.D.pos t
  movesD : Moves S.D.pos t
  diagonal : Commute t (MulAut.conj S.n t)
  power : ∃ m : ℕ, t^m = t ∧ S.A.X 1 ^ m = 1

namespace Rotation
variable {S} (r : S.Rotation)
include r

theorem start {t : G} (b : Spreads S.B.pos t) {H : Subgroup G}
    (u : t ∈ H) (n : S.n ∈ H) (x : S.A.X 1 ∈ H) : S.A.pos ≤ H := by
  have a : MulAut.conj S.n (S.A.X 1) ∈ S.B.pos := r.first ▸ move_intro S.n (S.A.X_mem 1)
  have m : MulAut.conj S.n (S.A.X 1) ∈ H := H.mul_mem (H.mul_mem n x) (H.inv_mem n)
  have k := b H u _ a ((map_ne_one_iff (MulAut.conj S.n) (MulAut.conj S.n).injective).mpr
    (nonzero S.A)) m
  have h := carry (H.inv_mem n) k
  rwa [←r.first,move_inv] at h

theorem regular {t : G} (z : S.Regular t) : ∃ x y : G, closure {x,y} = ⊤ := by
  let x := t * S.A.X 1
  let y := S.D.X 1 * S.n
  let H := closure ({x,y} : Set G)
  refine ⟨x,y,?_⟩
  have a : x ∈ H := subset_closure (Set.mem_insert _ _)
  have d : y ∈ H := subset_closure (Or.inr rfl)
  obtain ⟨m,p,q⟩ := z.power
  obtain ⟨u,b⟩ := separate p q z.first a
  have h := z.movesC.transport S.n
  rw [←r.last,←move_mul,mul_inv_cancel,move_one] at h
  obtain ⟨w,n⟩ := isolate (S.D.X_mem 1) (nonzero _) z.spreadsD z.movesD h z.diagonal u d
  exact r.full n (r.start z.spreadsB u n b) w

end Rotation
end Axes

end QIso.Supplement.MixedPair
