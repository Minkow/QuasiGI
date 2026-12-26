import Supplement.PolarPair.Residual
import Supplement.CommutingCopies

/-!
# The elementary subgroup of a polar group

All translations are taken inside the derived group. A spare
hyperbolic pair supplies every admissible long translation, including
in the alternating case in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Simplicity
open Module Submodule Subgroup Recognition Isometry PolarPair
open Polar hiding step
universe v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {g h : V ≃ₗ[K] V}

def At (O : Model K V) (x : V) (g : V ≃ₗ[K] V) : Prop :=
  ∃ w t, O.B x w = 0 ∧ Slide O x w t g

def generators (O : Model K V) : Set (V ≃ₗ[K] V) :=
  {g | g ∈ Recognition.Derived O ∧ ∃ x, x ≠ 0 ∧ Singular O x ∧ At O x g}

def elementary (O : Model K V) := Subgroup.closure (generators O)

theorem contained (O : Model K V) : elementary O ≤ Recognition.Derived O :=
  (Subgroup.closure_le _).mpr (fun _ h => h.1)

theorem At.move (a : At O x g) (b : h ∈ fullGroup O) : At O (h x) (h*g*h⁻¹) := by
  obtain ⟨v,t,p,u⟩ := a
  exact ⟨h v,t,(b.1 _ _).trans p,u.conj b⟩

theorem At.rescale {c : K} (n : c ≠ 0) (a : At O (c • x) g) : At O x g := by
  obtain ⟨w,t,p,u⟩ := a
  rw [O.B.scale_left] at p
  have v : O.B x w = 0 := (mul_eq_zero.mp p).resolve_left ((map_ne_zero O.B.σ).mpr n)
  exact ⟨_,_,by rw [O.B.scale,v,mul_zero],u.scale⟩

theorem At.mul (s : Singular O x) (a : At O x g) (b : At O x h) : At O x (g*h) := by
  obtain ⟨u,c,p,r⟩ := a
  obtain ⟨v,d,q,t⟩ := b
  exact ⟨u+v,_,by rw [O.B.add,p,q,zero_add],r.mul t s p q⟩

theorem At.central (s : Singular O x) (a : At O x g) (b : At O x h) :
    ∃ d, Long O x d ⁅g,h⁆ := by
  obtain ⟨u,c,p,r⟩ := a
  obtain ⟨v,d,q,t⟩ := b
  have l := r.mul t s p q
  have k := t.mul r s q p
  rw [add_comm v u] at k
  have e := l.difference k s (by rw [O.B.add,p,q,zero_add])
  rw [mul_inv_rev,←mul_assoc] at e
  exact ⟨_,e⟩

theorem At.fixes (s : Singular O x) (a : At O x g) : g x = x := by
  obtain ⟨w,t,p,h⟩ := a
  exact h.fixes s.1 (O.B.flip_zero p)

theorem commutator_long [Finite V] [Finite K] {H : Subgroup (V ≃ₗ[K] V)}
    (hi : 5 ≤ finrank K V) (sub : H ≤ fullGroup O)
    (short : ∀ {v w}, Singular O v → Singular O w → O.B v w = 0 → HasShort H O v w)
    (deep : ∀ {v w}, Singular O v → Singular O w → O.B v w = 0 → HasShort ⁅H,H⁆ O v w)
    {t : K} (base : ∀ {v}, Singular O v → HasLong H O v t)
    (s : Singular O x) (a : PolarPair.Admits O t) : HasLong ⁅H,H⁆ O x t := by
  obtain ⟨P,m,n⟩ := spare O (K ∙ x) (by have := size_line K x; omega)
  have b := m _ (mem_span_singleton_self x)
  have c := n _ (mem_span_singleton_self x)
  have r := FullDegree.singular_u P
  obtain ⟨f,h,u⟩ := short (show Singular O P.v from ⟨P.vv,P.qv⟩) s c
  obtain ⟨g,l,k⟩ := base r
  refine extract_long k r s b a (sub h) ?_
    (deep r (s.scale t) (by rw [O.B.scale,b,mul_zero]))
    (Subgroup.commutator_mem_commutator h l)
  rw [u,step,P.vu,O.B.flip_zero b,one_smul,mul_zero,zero_smul,add_zero]

theorem long [Finite V] [Finite K] (hi : 5 ≤ finrank K V) (s : Singular O x)
    {t : K} (a : PolarPair.Admits O t) : HasLong (Recognition.Derived O) O x t := by
  refine commutator_long hi le_rfl ?_ (fun t u b => short_derived hi t u b)
    (fun v => a.realize v) s a
  intro v w p q l
  obtain ⟨f,k⟩ := Recognition.root p q l
  exact ⟨_,f.property,k⟩

end QIso.Supplement.Simplicity
