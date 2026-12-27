import Quasigroup.FibreNodeProjection
import Quasigroup.FibreActionDetect

/-!
# One orbit label per simple position

Let N_i be the product of all the other factors. Its orbits are
taken on the existing auxiliary set. A lift moves both the position
and the orbit. The subgroup N_i need not be normal in the full group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.OrbitLabels
open Subgroup Equiv Consistency Glue Glue.Active
universe u
open FibreAction
variable {I G H : Type u} [Group G] [Group H] {T : I → Type u} [∀ i, Group (T i)]
  {π : H →* G}

variable (D : Extension T π) (B : Board H)

def other (i : I) : Subgroup H :=
  ((Pi.evalMonoidHom T i).ker).map D.shift

theorem mem_other (i : I) (g : H) :
    g ∈ other D i ↔ ∃ x : ∀ i, T i, x i = 1 ∧ D.shift x = g := Iff.rfl

abbrev Label := Σ i : I, Classes B (other D i)

def mark (i : I) (y : B.X) : Label D B := ⟨i,name B (other D i) y⟩

theorem marked (z : Label D B) : ∃ i y, z = mark D B i y := by
  obtain ⟨i,q⟩ := z
  obtain ⟨y,rfl⟩ := FibreAction.onto B (other D i) q
  exact ⟨i,y,rfl⟩

theorem same_mark (i : I) (y z : B.X) :
    mark D B i y = mark D B i z ↔
      ∃ x : ∀ i, T i, x i = 1 ∧ B.act (D.shift x) y = z := by
  have same : mark D B i y = mark D B i z ↔
      name B (other D i) y = name B (other D i) z :=
    ⟨fun h => eq_of_heq (Sigma.mk.inj h).2,fun h => congrArg (fun t => (⟨i,t⟩ : Label D B)) h⟩
  rw [same,FibreAction.eq]
  constructor
  · rintro ⟨g,hg,e⟩
    obtain ⟨x,h,rfl⟩ := (mem_other D i g).mp hg
    exact ⟨x,h,e⟩
  rintro ⟨x,h,rfl⟩
  exact ⟨_,(mem_other D i _).mpr ⟨x,h,rfl⟩,rfl⟩

variable [Fintype I] [∀ i, IsSimpleGroup (T i)] (na : ∀ i, Diagonal.Nonabelian (T i))

theorem conjugates (g : H) (i : I) {a : H} (ha : a ∈ other D i) :
    g*a*g⁻¹ ∈ other D (D.move na g i) := by
  obtain ⟨x,h,rfl⟩ := (mem_other D i a).mp ha
  exact (mem_other D _ _).mpr
    ⟨D.byLift g x,(D.track na g x i).mpr h,D.conjugate g x⟩

def post (g : H) (z : Label D B) : Label D B :=
  ⟨D.move na g z.1,Quotient.map (B.act g) (by
    rintro x _ ⟨a,ha,rfl⟩
    exact ⟨_,conjugates D na g z.1 ha,by simp⟩) z.2⟩

theorem post_mark (g : H) (i : I) (y : B.X) :
    post D B na g (mark D B i y) = mark D B (D.move na g i) (B.act g y) := rfl

theorem post_one (z : Label D B) : post D B na 1 z = z := by
  obtain ⟨i,y,rfl⟩ := marked D B z
  rw [post_mark,map_one,map_one,Perm.one_apply,Perm.one_apply]

theorem post_mul (g h : H) (z : Label D B) :
    post D B na (g*h) z = post D B na g (post D B na h z) := by
  obtain ⟨i,y,rfl⟩ := marked D B z
  rw [post_mark,post_mark,post_mark,map_mul,map_mul,Perm.mul_apply,Perm.mul_apply]

def action : H →* Perm (Label D B) where
  toFun g :=
    { toFun := post D B na g
      invFun := post D B na g⁻¹
      left_inv := fun _ => by rw [←post_mul,inv_mul_cancel,post_one]
      right_inv := fun _ => by rw [←post_mul,mul_inv_cancel,post_one] }
  map_one' := Perm.ext (post_one D B na)
  map_mul' g h := Perm.ext (post_mul D B na g h)

end QIso.Supplement.OrbitLabels
