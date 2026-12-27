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

theorem stored_at [Finite V] (B : Packet C i) (h : B.matrix ∈ H)
    (b : FullDegree.Flat O)
    (x : ∀ {j}, i ≠ j → Roots H O (E C i) (E C j))
    (z : ∀ {j}, i ≠ j → Roots H O (F C i) (F C j)) :
    HasLong H O (F C i) B.d := by
  rcases B.branch with ⟨_,_,_,_,t,_⟩|⟨j,r,u,v,a,e⟩
  · exact (t (b _)).elim
  have ne : i ≠ j := fun k => r.ne (congrArg Fin.val k)
  have pos := x ne 1
  have neg := z ne 1
  rw [one_smul] at neg pos
  have s := B.fst
  have t := B.snd
  rw [u,a] at s
  rw [v,e] at t
  have m := pos.mem s.short
  have r : B.r ∈ H := (H.mul_mem_cancel_left m).mp
    ((H.mul_mem_cancel_right (H.inv_mem m)).mp h)
  obtain ⟨g,k,p⟩ := neg
  obtain ⟨f,_,w⟩ := B.seed.good.realize (singF C i)
  have z := w.slide.mul p.slide (singF C _) (O.B.zero_right _) (FF C _ _)
  rw [zero_add,O.B.zero_left,mul_zero,add_zero,add_zero] at z
  have e : B.r = f*g := LinearEquiv.ext (fun i => (t i).trans (z i).symm)
  rw [e] at r
  exact ⟨f,(H.mul_mem_cancel_right k).mp r,w⟩

theorem central_if (ne : j ≠ i) (l : ContainsLinear C H)
    (p : E C i ∈ growth H (singE C j)) (b : ¬ FullDegree.Flat O ∨ (2 : K) ≠ 0) {t : K}
    (m : Admits O t) : HasLong H O (E C j) t := by
  obtain ⟨a,r⟩ := FullDegree.coefficient m b
  have f := l.positive ne 1
  rw [one_smul] at f
  obtain ⟨g,mg,k⟩ := f
  obtain ⟨w,mw,_,q⟩ := p.2 a
  refine ⟨_,closed mg mw,FullDegree.scalar_formula (singE C _) (by rw [EF,if_neg ne])
    (by rw [O.B.scale,EE,mul_zero]) k.slide q ?_ r⟩
  rw [O.B.scale,FE,if_pos rfl,mul_one]

theorem central_at (ne : j ≠ i) (l : ContainsLinear C H)
    (p : E C i ∈ growth H (singE C j)) (b : ¬ FullDegree.Flat O) {t : K}
    (m : Admits O t) : HasLong H O (E C j) t :=
  central_if ne l p (Or.inl b) m

def Edges (C : Chart O n) (H : Subgroup (V ≃ₗ[K] V)) : Prop :=
  (∀ {i j}, i ≠ j → Roots H O (E C i) (E C j)) ∧
  (∀ {i j}, i ≠ j → Roots H O (F C i) (F C j))

theorem Edges.opposite (e : Edges C H) (ne : i ≠ j) (l : ContainsLinear C H) :
    ∃ g ∈ H, g (E C j) = F C j := by
  obtain ⟨f,t,_,s⟩ := l.send_E j i
  obtain ⟨g,m,u⟩ := to_other ne (e.1 ne) (e.2 ne)
  exact ⟨g*f,H.mul_mem m t,show g (f (E C j)) = F C j by rw [s,u]⟩

variable [Finite V] (B : Packet C i) (l : ContainsLinear C H) (h : B.matrix ∈ H)
include B l h

theorem gets_central (sub : H ≤ fullGroup O) (d : j ≠ i) (e : Edges C H) :
    HasLong H O (E C j) B.d := by
  by_cases b : FullDegree.Flat O
  · obtain ⟨g,t,p⟩ := to_other d (e.1 d) (e.2 d)
    have u := (B.stored_at h b e.1 e.2).conj (H.inv_mem t) (sub (H.inv_mem t))
    rwa [show g⁻¹ (F C i) = E C j from g.symm_apply_eq.mpr p.symm] at u
  exact central_at d l ((e.1 d).grows _ (EE _ _ _)) b B.seed.good

theorem full (sub : H ≤ fullGroup O) (r : j.val < i.val) (e : Edges C H) :
    FullAt H O (E C j) := by
  have d : j ≠ i := fun h => r.ne (congrArg Fin.val h)
  have a (k : Fin n) : E C k ∈ growth H (singE C j) := by
    by_cases eq : j = k
    · subst k
      exact own _ _
    exact (e.1 eq).grows _ (EE _ _ _)
  exact ⟨nzE _ _,singE _ _,seed_all B.seed (singE _ _) (l.scale_E (by omega) _)
      (B.gets_central l h sub d e),B.at_point l h r a⟩

end Packet

end QIso.Supplement.PolarPair
