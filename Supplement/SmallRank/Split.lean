import Supplement.SmallRank.Anisotropic

/-!
# One extra hyperbolic pair

The conjugated translation sends the negative endpoint to a
linear combination of that endpoint and its image under the
conjugator. Two subtractions expose the positive short roots.
Now the unconjugated translation gives the negative ones.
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

local notation "L" => E C i
local notation "R" => F C i
variable (B : Packet C i) (l : ContainsLinear C H) (h : B.matrix ∈ H)
include B l h

theorem positive (r : j.val < i.val) (d : i.val < k.val)
    (u : B.u = E C k) (f : B.f = 0) : Roots H O (E C j) (E C k) := by
  have ji : j ≠ i := fun e => r.ne (congrArg Fin.val e)
  have ik : i ≠ k := fun e => d.ne (congrArg Fin.val e)
  have m := (l.positive ji).conj h B.iso
  have e : B.a R = R + (-O.s.η) • E C k := by
    rw [B.fst,Recognition.step,u,f,EF,if_pos rfl,EF,if_neg ik.symm,mul_zero,zero_smul,
      add_zero,zero_mul,zero_smul,add_zero]
  have t : O.B (B.a R) R = 0 := by
    rw [e,O.B.add_left,O.B.scale_left,FF,EF,if_neg ik.symm,mul_zero,zero_add]
  have x : O.B (E C j) R = 0 := by rw [EF,if_neg ji]
  have y : O.B (E C j) (B.a R) = 0 := by rw [e,O.B.add,x,O.B.scale,EE,mul_zero,zero_add]
  rw [(B.before r).1,B.slide.perp t] at m
  have z := m.remove (l.positive ji)
    (mul_ne_zero ((map_ne_zero O.s.σ).mpr (eta_ne O)) B.visible)
    (singE C j) (singF C i) x y (O.B.flip_zero t)
  rw [e] at z
  exact z.remove (l.positive ji) (neg_ne_zero.mpr (eta_ne O)) (singE C j) (singF C i)
    x (EE _ _ _) (by rw [FE,if_neg ik])

theorem negative (r : j.val < i.val) (d : i.val < k.val)
    (u : B.u = E C k) (v : B.v = F C k) (f : B.f = 0) :
    Roots H O (F C j) (F C i) := by
  have ji : j ≠ i := fun e => r.ne (congrArg Fin.val e)
  have ik : i ≠ k := fun e => d.ne (congrArg Fin.val e)
  have jk : j ≠ k := fun e => (r.trans d).ne (congrArg Fin.val e)
  have m := all_E l (positive B l h r d u f) jk ik 1
  rw [one_smul] at m
  have t := B.fst
  rw [u,f] at t
  have a := m.mem t.short
  have q : B.r ∈ H := (H.mul_mem_cancel_left a).mp
    ((H.mul_mem_cancel_right (H.inv_mem a)).mp h)
  have z := (l.mixed jk.symm).conj q (inside O B.r_mem)
  have w := B.snd.fixes (FF C i j) (by rw [v,FF])
  rw [w,B.snd.perp (show O.B R (E C k) = 0 by rw [FE,if_neg ik]),
    v,FE,if_pos rfl,mul_one] at z
  exact z.remove (l.mixed jk.symm) ((map_ne_zero O.s.σ).mpr (eta_ne O))
    (singF C j) (singE C k) (by rw [FE,if_neg jk]) (FF _ _ _) (by rw [EF,if_neg ik.symm])

theorem ready [Finite K] [Finite V] (large : 1 < Nat.card (LowPolar.fixedUnits O.s))
    (r : j.val < i.val) (sub : H ≤ fullGroup O) : Ready H O := by
  rcases B.branch with ⟨_,_,u,v,s,z⟩|⟨k,d,u,v,f,_⟩
  · exact anisotropic_ready B l h large r u v s z
  have jk : j ≠ k := fun e => (r.trans d).ne (congrArg Fin.val e)
  have ji : j ≠ i := fun e => r.ne (congrArg Fin.val e)
  have edges : Packet.Edges C H := ⟨all_E l (positive B l h r d u f) jk,
    all_F l (negative B l h r d u v f) ji⟩
  obtain ⟨g,m,t⟩ := edges.opposite ji.symm l
  refine ⟨_,B.full l h sub r edges,g,m,?_⟩
  rw [t,EF,if_pos rfl]
  exact neg_ne_zero.mpr (eta_ne O)

omit B h l in
theorem three [Finite K] [Finite V] [IsSimpleGroup T]
    (lo : 5 ≤ finrank K V) (large : 4 < Nat.card K)
    (e : T ≃* Projectivization (fullGroup O)) : Generated T 3 := by
  obtain ⟨n,C,few,ani⟩ := maximal_chart O
  have d := C.rank
  have m : 2 ≤ n := by omega
  obtain ⟨B⟩ := packet C (site m 1) (Or.inr (fixed_room O large))
    (fun z => by change 1+1 < n; omega) few ani
  apply with_linear C m large e [⟨B.matrix,B.mem⟩]
  intro H s a t
  exact ready B a (t _ List.mem_cons_self) (fixed_room O large) (j := site m 0) (by change 0 < 1; decide)
    (s.trans (inside O))

end QIso.Supplement.SmallRank
