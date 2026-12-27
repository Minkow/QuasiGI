import Supplement.AffinePolar.Translations

/-!
# A well-defined additive map on the complementary space

Forget the last coordinate in each chart. Its possible values need
not be unique. The incidence test against all boundary directions
determines the entire projected vector independently of that choice.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.AffinePolar
open Module Submodule Recognition Isometry
open Polar hiding step
universe v u
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {O : Model K V} {D : Model K W} {x y z : V} {a b c : K}

def Graph (e : PolarPoint O ≃ PolarPoint D) (P : Pair O) (Q : Pair D)
    (v : P.part.rest) (w : Q.part.rest) :=
  ∃ a b, Link e (chart P v.val a) (chart Q w.val b)

variable {e : PolarPoint O ≃ PolarPoint D} {P : Pair O} {Q : Pair D}
  {v z : P.part.rest} {w t : Q.part.rest}

theorem Graph.symm (g : Graph e P Q v w) : Graph e.symm Q P w v := by
  obtain ⟨a,b,l⟩ := g
  exact ⟨b,a,l.symm⟩

theorem Based.total (h : Based e P Q) (v : P.part.rest) : ∃ w, Graph e P Q v w := by
  obtain ⟨a,p⟩ := exists_chart P v
  obtain ⟨w,b,t⟩ := h.chart p
  exact ⟨w,a,b,t⟩

theorem Graph.eval (g : Graph e P Q z t) (h : Based e P Q) {f : K → K}
    (k : ∀ a, Link e (edge P v a) (edge Q w (f a))) :
    Q.residual.B t w = -f (-P.residual.B z v) := by
  obtain ⟨a,b,l⟩ := g
  have u := l.orth (k (-P.residual.B z v)) h.col
  rw [incidence,incidence] at u
  exact eq_neg_of_add_eq_zero_left (u.mp (add_neg_cancel _))

theorem equal [Finite K] [Finite V] (d : Nonempty (Pair O))
    (h : ∀ r, Singular O r → r ≠ 0 → O.B x r = O.B y r) : x = y := by
  have a (r) (s : Singular O r) : O.B x r = O.B y r := by
    by_cases n : r = 0
    · rw [n,O.B.zero_right,O.B.zero_right]
    exact h r s n
  apply sub_eq_zero.mp
  apply O.B.reg
  intro z
  obtain ⟨u,v,w,i,j,k,e⟩ := spans O d z
  rw [O.B.sub_left,sub_eq_zero,e,O.B.sub_right,O.B.sub_right,O.B.add,O.B.add,
    a _ i,a _ j,a _ k]

variable [Finite V] [Finite W] [Finite K]

omit [Finite V] in
theorem Graph.unique (g : Graph e P Q z w) (j : Graph e P Q z t)
    (h : Based e P Q) (d : Nonempty (Pair Q.residual)) : w = t := by
  apply equal (O := Q.residual) d
  intro r a n
  obtain ⟨v,l⟩ := h.symm.residue n a
  obtain ⟨f,_,k⟩ := h.perm l.symm
  exact (g.eval h k).trans (j.eval h k).symm

theorem Based.additive (h : Based e P Q) (l : Translates e P)
    (d : Nonempty (Pair P.residual)) (r : Nonempty (Pair Q.residual)) :
    ∃ A : P.part.rest ≃+ Q.part.rest, ∀ v, Graph e P Q v (A v) := by
  choose a j using h.total
  have i : Function.Injective a := fun x y t =>
    (j x).symm.unique (t.symm ▸ (j y).symm) h.symm d
  have s : Function.Surjective a := by
    intro w
    obtain ⟨v,p⟩ := h.symm.total w
    exact ⟨v,(j v).unique p.symm h r⟩
  have u (x y) : a (x+y) = a x + a y := by
    apply equal (O := Q.residual) r
    intro v b n
    obtain ⟨z,m⟩ := h.symm.residue n b
    obtain ⟨f,p,k⟩ := h.perm m.symm
    rw [Q.residual.B.add_left,(j x).eval h k,(j y).eval h k,(j (x+y)).eval h k,
      P.residual.B.add_left,neg_add,l.additive h m.symm p k,neg_add]
  exact ⟨AddEquiv.ofBijective (AddMonoidHom.mk' a u) ⟨i,s⟩,j⟩

end QIso.Supplement.AffinePolar
