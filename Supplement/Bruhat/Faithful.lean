import Supplement.Bruhat.Diagonal
import Quasigroup.Diagonal

/-!
# Equality of diagonal actions in a simple group

The root pairs determine conjugation and the simple group is
centerless. Thus lifts of words with equal lattice actions agree
modulo the subgroup fixing all root labels and scales.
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

include D in
theorem nonabelian (i : I) : Diagonal.Nonabelian G :=
  ⟨(D.R i).X 1,(D.R i).Y 1,fun e => (D.R i).opposed_distinct e⟩

variable [IsSimpleGroup G]

theorem determined (i : I) {g h : G}
    (a : ∀ j, move g (D.R j).negRoot = (D.R j).negRoot)
    (b : ∀ j, move h (D.R j).negRoot = (D.R j).negRoot)
    (f : ∀ j t, MulAut.conj g ((D.R j).X t) = MulAut.conj h ((D.R j).X t)) : g = h := by
  have e : MulAut.conj g = MulAut.conj h := D.frame.determined a b f
  exact Diagonal.unique_inner (D.nonabelian i) fun x => DFunLike.congr_fun e x

variable [Fintype I] [Finite K] {D} (C : D.roots.Cartan)
include C

theorem same_weight (i : I) {g h : G} {v : Vector I} {a : Kˣ}
    (p : D.Acts v a g) (q : D.Acts v a h) : g = h := by
  apply D.determined i
  · intro j
    change move g (D.frame.neg j) = D.frame.neg j
    rw [←D.neg,normalize C p (P.neg (P.root j))]
  · intro j
    change move h (D.frame.neg j) = D.frame.neg j
    rw [←D.neg,normalize C q (P.neg (P.root j))]
  intro j t
  rw [(p j).pos,(q j).pos]

theorem agreement {l t : List I} (h : P.word t = P.word l) :
    (D.n l)⁻¹ * D.n t ∈ D.torus := by
  apply D.torus_mem.mpr
  constructor
  · intro x e
    rw [move_mul,D.rotate t e,D.unrotate l (P.word_root t e),h,Form.reverse_left]
  intro i a
  have p := ((Acts.basic C i a).rotate C t).unrotate C l
  rw [h,Form.reverse_left] at p
  rw [map_mul,MulAut.mul_apply]
  exact same_weight C i p (Acts.basic C i a)

theorem neutral {l : List I} (h : P.word l = AddMonoidHom.id _) : D.n l ∈ D.torus := by
  have p := agreement C (l := []) (t := l) h
  simpa only [n,List.map_nil,List.prod_nil,inv_one,one_mul] using p

end LocalData

end QIso.Supplement.SimplyLaced
