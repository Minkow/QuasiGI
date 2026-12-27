import Supplement.Fork.Torus
import Supplement.Fork.Extraction

/-!
# Two generators at a simply laced fork

In the binary case the rotation and one nonidentity element of
the initial root group suffice. Over larger fields use two initial
steps and the Cartan action. No group order, simplicity, outer
automorphism result or classification is used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace Roots
variable (D : Roots P K G) (F : Fork P) [Finite I]

def Entry : Prop := Nontrivial Kˣ →
  D.Cartan ∧ ∃ j k, P.Step F.order F.start j ∧ P.Step F.order j k

theorem binary (h : ∀ a : Kˣ, a = 1) {H : Subgroup G}
    (x : (D.R F.start).X 1 ∈ H) (n : D.n F.order ∈ H) : H = ⊤ := by
  apply D.full F n
  rintro _ ⟨s,rfl⟩
  by_cases z : s = 0
  · simp [z]
  have t : s = 1 := congrArg Units.val (h (Units.mk0 s z))
  rwa [t]

theorem nonbinary (C : D.Cartan) {j k : I}
    (h : P.Step F.order F.start j) (g : P.Step F.order j k)
    {a : Kˣ} (p : a ≠ 1) (gen : ∀ z, z ∈ Submonoid.powers a)
    {H : Subgroup G} (x : D.t F.start j a ∈ H)
    (y : (D.R F.start).X 1 * D.n F.order ∈ H) : H = ⊤ := by
  have w := C.weights F.distinct h g a
  have s := C.rotate_t h g a
  obtain ⟨n,m⟩ := Extraction.both (D.R F.start) x y (fun z => (w z).1)
    (b := a⁻¹) (fun z => by rw [s]; exact (w z).2)
    (by rw [s,C.fix_t]) p (inv_ne_one.mpr p) gen
  exact D.full F n m

theorem generators [Finite K] (e : D.Entry F) : ∃ x y : G, closure {x,y} = ⊤ := by
  obtain ⟨a,gen⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  by_cases p : a = 1
  · have h : ∀ b : Kˣ, b = 1 := by
      intro b
      obtain ⟨i,rfl⟩ := (Submonoid.mem_powers_iff _ a).mp (gen b)
      rw [p,one_pow]
    exact ⟨(D.R F.start).X 1,D.n F.order,D.binary F h
      (subset_closure (Set.mem_insert _ _)) (subset_closure (Or.inr rfl))⟩
  obtain ⟨C,j,k,h,g⟩ := e ⟨a,1,p⟩
  exact ⟨D.t F.start j a,(D.R F.start).X 1 * D.n F.order,
    D.nonbinary F C h g p gen (subset_closure (Set.mem_insert _ _))
      (subset_closure (Or.inr rfl))⟩
end Roots

def Pinned (G : Type v) [Group G] : Prop :=
  ∃ (J L : Type v) (_ : Finite J) (_ : Field L) (_ : Finite L)
    (Q : Form J) (D : Roots Q L G) (F : Fork Q), D.Entry F

theorem Pinned.pair (d : Pinned G) : ∃ x y : G, closure {x,y} = ⊤ := by
  obtain ⟨J,L,_,_,_,Q,D,F,h⟩ := d
  exact D.generators F h

end QIso.Supplement.SimplyLaced
