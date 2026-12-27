import Supplement.Amplification.Growth
import Supplement.Amplification.Weight
import Supplement.Shears.Transport

/-!
# From conjugate central characters to permutation degree

The elementary abelian label group is allowed to have a kernel.
Only one parameter on the detecting line must act nontrivially.
The paired directions contribute r disjoint central suborbits, and
the visible fraction recovers the missing scalar.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Supplement
open Subgroup Index MulAction Shears
universe u v w t s
variable {G : Type v} [Group G] {C R : Subgroup G} {X : Type w}
  {Z : Type t} [CommGroup Z]

namespace Amplification
open Equiv

variable {U : Type v} [Group U] {d : ℕ}

def Model (G : Type v) [Group G] (d : ℕ) : Prop :=
  ∃ (A J : Type v) (_ : AddCommGroup A) (_ : Group J)
    (_ : Finite A) (_ : Finite J) (p : ℕ) (_ : Fact p.Prime) (_ : Module (ZMod p) A)
    (ι : Multiplicative A →* G) (j : J →* Multiplicative A) (y : J) (r k : ℕ),
    ι (j y) ≠ 1 ∧ 1 < Nat.card J ∧ Weight ι j r ∧
    Growth ι j (Values p) ((Nat.card J - 1) * k) ∧ d ≤ r * Nat.card J * k

theorem Weight.map {A J : Type v} [CommGroup A] [Group J]
    {ι : A →* G} {j : J →* A} {r : ℕ} (h : Weight ι j r) (π : G →* U) :
    Weight (π.comp ι) j r := by
  obtain ⟨E,_,_,φ,C,R,a,l,c,b⟩ := h
  refine ⟨E,inferInstance,inferInstance,π.comp φ,C,R,a,l,fun x t => (c x t).map π,?_⟩
  intro y
  obtain ⟨z,h⟩ := b y
  exact ⟨z,congrArg π h⟩

theorem Model.mono {k : ℕ} (m : Model G d) (l : k ≤ d) : Model G k := by
  obtain ⟨A,J,a,b,c,jf,p,h,u,ι,j,y,r,t,n,o,w,f,s⟩ := m
  exact ⟨A,J,a,b,c,jf,p,h,u,ι,j,y,r,t,n,o,w,f,l.trans s⟩

theorem Model.transport (m : Model G d) (e : G ≃* U) : Model U d := by
  obtain ⟨A,J,a,b,c,jf,p,h,k,ι,j,y,r,l,n,t,w,f,s⟩ := m
  let π := e.toMonoidHom
  exact ⟨A,J,a,b,c,jf,p,h,k,π.comp ι,j,y,r,l,
    fun v => n (e.injective (v.trans (map_one e).symm)),t,w.map π,f.map π,s⟩

theorem Model.degree [Finite X] (m : Model G d) (ρ : G →* Perm X)
    (i : Function.Injective ρ) : d ≤ Nat.card X := by
  obtain ⟨A,J,_,_,_,_,p,_,_,ι,j,y,r,k,n,t,w,f,s⟩ := m
  obtain ⟨χ,h⟩ := Shears.detect ρ i (p := p) n
  exact s.trans (w.bound ρ (prime p) t (f.labels (ρ := ρ) χ.property h))

end Amplification

end QIso.Supplement
