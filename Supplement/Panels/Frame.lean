import Supplement.Weyl.Labels
import Supplement.Diagram.Action

/-!
# A generating family of pairs of opposite root groups

The root fields may have different sizes. Distinct simple roots
commute across signs. The two groups of one sign form an antichain
as a consequence of the rank-one relation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Panels
open Subgroup Equiv Hexagon
universe u v
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)] {G : Type v} [Group G]

structure Frame (I : Type u) (K : I → Type v) [∀ i, Field (K i)] (G : Type v) [Group G] where
  axis : ∀ i, Axis (K i) G
  cross : ∀ i j, i ≠ j → ∀ t s, Commute ((axis i).X t) ((axis j).Y s)
  span : ∀ H : Subgroup G, (∀ i, (axis i).pos ≤ H) → (∀ i, (axis i).negRoot ≤ H) → H = ⊤

namespace Frame
variable (P : Frame I K G)

abbrev pos (i : I) := (P.axis i).pos
abbrev neg (i : I) := (P.axis i).negRoot

theorem pos_le {i j : I} (h : P.pos i ≤ P.pos j) : i = j := by
  by_contra n
  obtain ⟨u,e⟩ := h ((P.axis i).X_mem 1)
  exact (P.axis i).opposed_distinct (e ▸ P.cross j i (Ne.symm n) u 1)

theorem neg_le {i j : I} (h : P.neg i ≤ P.neg j) : i = j := by
  by_contra n
  obtain ⟨u,e⟩ := h ((P.axis i).Y_mem 1)
  exact (P.axis i).opposed_distinct (e ▸ P.cross i j n 1 u)

theorem pos_injective : Function.Injective P.pos := fun _ _ e => P.pos_le e.le

theorem match_signs {i j k : I} {a : MulAut G}
    (h : a • P.pos i = P.pos j) (t : a • P.neg i = P.neg k) : j = k := by
  have x := (aut_mem (a := a)).mpr ((P.axis i).X_mem 1)
  have y := (aut_mem (a := a)).mpr ((P.axis i).Y_mem 1)
  rw [h] at x
  rw [t] at y
  obtain ⟨u,r⟩ := x
  obtain ⟨v,s⟩ := y
  by_contra n
  apply (P.axis i).opposed_distinct
  apply a.injective
  rw [map_mul,map_mul,←r,←s]
  exact (P.cross j k n u v).eq

def adjacent (i j : I) : Prop := ¬ ∀ x ∈ P.pos i, ∀ y ∈ P.pos j, Commute x y

theorem symmetric (i j : I) (h : P.adjacent i j) : P.adjacent j i :=
  fun k => h fun x m y n => (k y n x m).symm

theorem determined {a b : MulAut G} (h : ∀ i, a • P.neg i = P.neg i)
    (k : ∀ i, b • P.neg i = P.neg i)
    (e : ∀ i t, a ((P.axis i).X t) = b ((P.axis i).X t)) : a = b := by
  let H := MonoidHom.eqLocus a.toMonoidHom b.toMonoidHom
  have o : H = ⊤ := P.span H
    (by rintro i _ ⟨t,rfl⟩; exact e i t)
    (by rintro i _ ⟨t,rfl⟩; exact (P.axis i).agree (h i) (k i) (e i) t)
  exact MulEquiv.ext fun x => (show x ∈ H from o.ge (mem_top x))

end Frame

end QIso.Supplement.Panels
