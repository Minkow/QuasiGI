import Supplement.TwoLengths.Lattice

/-!
# Length and parity under reflection

The two even coordinates in a long root are necessary
for its preservation under the reflections at the short end
and for the count by duality.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

namespace V
open Node

theorem simple (i : Node) : (e i).pos := by
  cases i <;> norm_num [pos,root,short,long,e,norm,positive]

theorem twice (i : Node) (x : V) : s i (s i x) = x := by
  cases i <;> ext <;> simp only [s] <;> ring

theorem pivot (i : Node) : s i (e i) = -e i := by
  cases i <;> rfl

theorem reflect_neg (i : Node) (x : V) : s i (-x) = -s i x := by
  cases i <;> ext <;> simp only [s,show ∀ y : V, -y = V.mk (-y.a) (-y.b) (-y.c) (-y.d) from fun _ => rfl] <;> ring

theorem length (i : Node) (x : V) : (s i x).norm = x.norm := by
  cases i <;> simp only [s,norm] <;> ring

theorem long.reflect {x : V} (h : x.long) (i : Node) : (s i x).long := by
  refine ⟨by rw [length,h.1],?_⟩
  obtain ⟨_,a,b⟩ := h
  cases i <;> simp only [s] <;> omega

theorem root.reflect {x : V} (h : x.root) (i : Node) : (s i x).root :=
  h.imp (fun a => (length i x).trans a) (fun a => a.reflect i)

theorem root.neg {x : V} (h : x.root) : (-x).root := by
  rcases h with a|⟨a,b,c⟩
  · exact Or.inl (x.signs.trans a)
  exact Or.inr ⟨x.signs.trans a,dvd_neg.mpr b,dvd_neg.mpr c⟩

theorem not_negative {x : V} (a : x.pos) : ¬(-x).positive := by
  change ¬ (0 ≤ -x.a ∧ 0 ≤ -x.b ∧ 0 ≤ -x.c ∧ 0 ≤ -x.d)
  intro b
  have h := a.2
  unfold positive at h
  have z : x.a = 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 0 := by omega
  have m := a.1
  norm_num [root,short,long,norm,z.1,z.2.1,z.2.2.1,z.2.2.2] at m

theorem height_positive {x : V} (a : x.pos) : 0 < x.ht := by
  have h := a.2
  have k : ¬ (0 ≤ -x.a ∧ 0 ≤ -x.b ∧ 0 ≤ -x.c ∧ 0 ≤ -x.d) := not_negative a
  unfold positive at h
  unfold ht
  omega

end V

end QIso.Supplement.TwoLengths
