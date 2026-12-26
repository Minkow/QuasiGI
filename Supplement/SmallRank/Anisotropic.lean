import Supplement.SmallRank.Offset
import Supplement.PolarPair.Central

/-!
# The two-pair chart with a nonzero anisotropic part

The mixed roots supply one endpoint in the parameter space.
The conjugated translation produces a vector with nonzero
coefficient at the opposite endpoint. A diagonal removes the
anisotropic part. The resulting two endpoints read both
remaining directions.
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

open Steinberg
local notation "L" => E C i
local notation "R" => F C i
variable (B : Packet C i) (l : ContainsLinear C H) (h : B.matrix ∈ H)
include B l h

theorem endpoint [Finite K] (large : 1 < Nat.card (LowPolar.fixedUnits O.s)) (r : j.val < i.val)
    {b c : C.W} (u : B.u = tail C b) (v : B.v = tail C c)
    (s : ¬ Singular O B.v) (z : B.f ≠ 0) :
    L ∈ growth H (singE C j) := by
  obtain ⟨a,_,d⟩ := nontrivial_fixed (O := O) large
  have ne : i ≠ j := fun e => r.ne (congrArg Fin.val e.symm)
  let U := growth H (singE C j)
  let A := SL.diagonalPair ne a
  let D := linear C A
  have f : R ∈ U := (l.positive ne.symm).grows _ (by rw [EF,if_neg ne.symm])
  have e : D L = (a : K) • L := by
    rw [show D = linear C (SL.diagonalPair ne a) from rfl,on_E C (SL.weights ne a)]
    simp [scalars]
  obtain ⟨m,_,p⟩ := scaled_F C (SL.weights ne a) i
  obtain ⟨x,y,t,q⟩ := separate (O := O) d e ⟨m,p⟩ (by rw [FE,if_pos rfl]) (FF C i i) f
  let W := offset U D O L R a
  have b' : B.u ∈ W := by rw [u]; exact t _ (tail_fixed C A b) (F_tail _ _ _)
  have c' : B.v ∈ W := by rw [v]; exact t _ (tail_fixed C A c) (F_tail _ _ _)
  have ma (w : V) (k : w ∈ W) : B.a w ∈ W := by
    rw [B.fst,Recognition.step]
    exact W.add_mem (W.add_mem k (W.add_mem (W.smul_mem _ b') (W.smul_mem _ x))) (W.smul_mem _ x)
  have mv : B.matrix R ∈ W := by
    rw [B.slide,Recognition.step]
    exact W.add_mem (W.add_mem y (W.add_mem (W.smul_mem _ (ma _ c')) (W.smul_mem _ (ma _ y))))
      (W.smul_mem _ (ma _ y))
  have w := grow_move f h B.iso (B.before r).1
  obtain ⟨a',n,e'⟩ := scaled_E C (SL.weights ne a) j
  exact q _ mv w (move_line w (l A) (linear_iso C A) e' n) (B.tail_visible s z).2

theorem anisotropic_ready [Finite K] (large : 1 < Nat.card (LowPolar.fixedUnits O.s)) (r : j.val < i.val)
    {b c : C.W} (u : B.u = tail C b) (v : B.v = tail C c)
    (s : ¬ Singular O B.v) (z : B.f ≠ 0) : Ready H O := by
  have p := endpoint B l h large r u v s z
  have ne : j ≠ i := fun e => r.ne (congrArg Fin.val e)
  have a (k : Fin n) : E C k ∈ growth H (singE C j) := by
    by_cases t : k = i
    · exact t.symm ▸ p
    have f := elementary_fixed_E (C := C) t 1 ne.symm
    have y := grow_move p (l _) (linear_iso C _) f
    rw [elementary_E,one_smul] at y
    exact ((growth H _).add_mem_iff_right p).mp y
  have q : FullAt H O (E C j) :=
    ⟨nzE _ _,singE _ _,fun _ m => Packet.central_at ne l p (fun flat => s (flat _)) m,
      B.at_point l h r a⟩
  obtain ⟨g,m,t,e⟩ := l.send_E j i
  have w := q.conj m t
  rw [e] at w
  exact ⟨L,w,_,h,(B.tail_visible s z).1⟩

end QIso.Supplement.SmallRank
