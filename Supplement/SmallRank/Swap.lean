import Supplement.SmallRank.Split

/-!
# Exchanging the endpoints of just one hyperbolic pair

The exchange need not belong to the derived group. Its
conjugate of a linear subgroup does.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallRank
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]

open Recognition Trim
variable {i j k : Fin n} {H : Subgroup (V ≃ₗ[K] V)}
  {x w : V} {g : V ≃ₗ[K] V} {a : K}

open LowPolar
variable (P : Pair O)

def swap := extend P (exchange O)

theorem swap_first : swap P P.u = P.v := by
  have u := evaluate P (exchange O) (1,0) 0
  simp only [exchange_apply,Sesqui.Part.apply,show P.part.put = P.put from rfl,
    Pair.put,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_zero,add_zero,
    zero_smul,one_smul,zero_add,mul_zero] at u
  exact u

theorem swap_second : swap P P.v = -O.s.η • P.u := by
  have u := evaluate P (exchange O) (0,1) 0
  simp only [exchange_apply,Sesqui.Part.apply,show P.part.put = P.put from rfl,
    Pair.put,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_zero,add_zero,
    zero_smul,one_smul,zero_add,mul_one] at u
  exact u

theorem swap_fixes (p : O.B P.u x = 0) (q : O.B P.v x = 0) : swap P x = x := by
  have m : x ∈ P.part.rest := by
    apply (P.part.orth _).mpr
    intro y
    change O.B (y.1 • P.u + y.2 • P.v) x = 0
    rw [O.B.add_left,O.B.scale_left,O.B.scale_left,p,q,mul_zero,mul_zero,zero_add]
  have h := evaluate P (exchange O) 0 ⟨x,m⟩
  simp only [map_zero,Sesqui.Part.apply,zero_add] at h
  exact h

def swapGroup (P : Pair O) (H : Subgroup (V ≃ₗ[K] V)) :=
  H.comap (MulAut.conj (swap P)).toMonoidHom

theorem around (base : ContainsLinear C H) (ne : i ≠ j) (l : ContainsLinear C (swapGroup (planePair C i) H)) :
    Packet.Edges C H := by
  let P := planePair C i
  have s : swap P ∈ fullGroup O := swap_mem P
  have p : swap P (E C i) = F C i := swap_first P
  have q : swap P (F C i) = -O.s.η • E C i := swap_second P
  have u : swap P (E C j) = E C j := swap_fixes P (EE C i j)
    (show O.B (F C i) (E C j) = 0 by rw [FE,if_neg ne])
  have v : swap P (F C j) = F C j := swap_fixes P
    (show O.B (E C i) (F C j) = 0 by rw [EF,if_neg ne]) (FF C i j)
  have move {x y : V} (b : Roots (swapGroup P H) O x y) : Roots H O (swap P x) (swap P y) := by
    intro c
    obtain ⟨g,m,a⟩ := b c
    rw [←map_smul]
    exact ⟨_,m,a.conj s⟩
  have e := move (l.positive ne.symm)
  have f := move (l.positive ne)
  rw [q,u] at e
  rw [p,v] at f
  exact ⟨all_E base (e.unscale (neg_ne_zero.mpr (eta_ne O))) ne.symm,all_F base f ne⟩

end QIso.Supplement.SmallRank
