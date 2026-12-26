import Supplement.PolarPair.Extract
import Supplement.PolarPair.Split
import Supplement.FullDegree.Scalar

/-!
# Recovering the long roots

When some vector is nonsingular the commutator formula supplies the
necessary scalar. Otherwise the residual space is zero. Removing the
two short roots exposes the stored long root.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {H : Subgroup (V ≃ₗ[K] V)}
open Trim
variable {n : ℕ} {C : Chart O n} {i j : Fin n}
variable {m : 3 ≤ n}

namespace Packet
variable (B : Packet C m)
local notation "j₂" => site m 2
local notation "L" => E C j₂
local notation "R" => F C j₂

variable [Finite V] (l : ContainsLinear C H) (h : B.matrix ∈ H)
include B l h

theorem stored (sub : H ≤ fullGroup O) (b : FullDegree.Flat O) : HasLong H O R B.d := by
  rcases B.branch with ⟨_,_,_,_,t,_⟩|⟨j,r,u,v,a,e⟩
  · exact (t (b _)).elim
  have pos := B.positive l h sub (low_away (m := m) 2 r) 1
  have neg := B.negative l h sub (low_away (m := m) 2 r) 1
  rw [one_smul] at neg pos
  have s := B.fst
  have t := B.snd
  rw [u,a] at s
  rw [v,e] at t
  have m := pos.mem s.short
  have r : B.r ∈ H := (H.mul_mem_cancel_left m).mp
    ((H.mul_mem_cancel_right (H.inv_mem m)).mp h)
  obtain ⟨g,k,p⟩ := neg
  obtain ⟨f,_,w⟩ := B.seed.good.realize (singF C j₂)
  have z := w.slide.mul p.slide (singF C _) (O.B.zero_right _) (FF C _ _)
  rw [zero_add,O.B.zero_left,mul_zero,add_zero,add_zero] at z
  have e : B.r = f*g := LinearEquiv.ext (fun i => (t i).trans (z i).symm)
  rw [e] at r
  exact ⟨f,(H.mul_mem_cancel_right k).mp r,w⟩

theorem gets_central (sub : H ≤ fullGroup O) : HasLong H O (E C (site m 0)) B.d := by
  have d := apart m (by decide : (0 : Fin 3) ≠ 2)
  by_cases b : FullDegree.Flat O
  · obtain ⟨g,t,p⟩ := to_other d (B.positive l h sub d) (B.negative l h sub d)
    have u := (B.stored l h sub b).conj (H.inv_mem t) (sub (H.inv_mem t))
    rwa [show g⁻¹ R = E C (site m 0) from g.symm_apply_eq.mpr p.symm] at u
  obtain ⟨a,r⟩ := FullDegree.coefficient B.seed.good b
  have t := l.positive d 1
  rw [one_smul] at t
  obtain ⟨g,mg,k⟩ := t
  obtain ⟨j,mj,p⟩ := B.positive l h sub d a
  refine ⟨⁅g,j⁆,?_,FullDegree.scalar_formula (singE C _) (by rw [EF,if_neg d])
    (by rw [O.B.scale,EE,mul_zero]) k.slide p.slide ?_ r⟩
  · rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem mg mj) (H.inv_mem mg)) (H.inv_mem mj)
  rw [O.B.scale,FE,if_pos rfl,mul_one]

theorem points (sub : H ≤ fullGroup O) :
    FullAt H O (E C (site m 0)) ∧ FullAt H O (F C (site m 0)) := by
  have p : FullAt H O (E C (site m 0)) :=
    ⟨nzE _ _,singE _ _,seed_all B.seed (singE _ _) (l.scale_E (by omega) _)
      (B.gets_central l h sub),B.grows l h sub⟩
  refine ⟨p,?_⟩
  obtain ⟨f,u,v,s⟩ := l.send_E (site m 0) j₂
  have q := p.conj u v
  rw [s] at q
  have ne := apart m (by decide : (2 : Fin 3) ≠ 0)
  obtain ⟨g,k,u⟩ := to_other ne (B.positive l h sub ne) (B.negative l h sub ne)
  exact u ▸ q.conj k (sub k)

end Packet

end QIso.Supplement.PolarPair
