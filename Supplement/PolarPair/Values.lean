import Supplement.PolarPair.Support
import Supplement.PolarPair.Filtration

/-!
# The directions of the conjugated translation

The two parameters are perpendicular to each pair through the pivot.
The pivot and parameter after conjugation have an invertible
pairing matrix with the original endpoints.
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
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim
variable {n : ℕ} {C : Chart O n} {i j : Fin n}
variable {m : 3 ≤ n}

theorem low_away {j : Fin n} (a : Fin 3) (h : 3 ≤ j.val) : site m a ≠ j :=
  fun e => a.isLt.not_ge (h.trans_eq (congrArg Fin.val e).symm)

namespace Packet
variable {k : Fin n} (B : Packet C k)
local notation "j₂" => k
local notation "L" => E C j₂
local notation "R" => F C j₂

theorem clear (i : Fin n) (r : i.val ≤ k.val) :
    O.B (E C i) B.u = 0 ∧ O.B (F C i) B.u = 0 ∧
    O.B (E C i) B.v = 0 ∧ O.B (F C i) B.v = 0 := by
  rcases B.branch with ⟨b,c,x,y,_⟩ | ⟨j,k,x,y,_⟩
  · rw [x,y]
    exact ⟨E_tail _ _ _,F_tail _ _ _,E_tail _ _ _,F_tail _ _ _⟩
  have d : i ≠ j := fun h => k.not_ge (h ▸ r)
  rw [x,y,EE,FE,EF,FF,if_neg d,if_neg d]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem unit : O.B (B.a R) L = 1 := by
  have t := B.fst.fixes (EE C j₂ j₂) (O.B.flip_zero (B.clear j₂ le_rfl).1)
  exact (congrArg (O.B (B.a R)) t.symm).trans
    (((inside O B.a_mem).1 _ _).trans (by rw [FE,if_pos rfl]))

theorem cross : O.B (B.a B.v) L = 0 := by
  have u := B.clear j₂ le_rfl
  have t := B.fst.fixes (EE C j₂ j₂) (O.B.flip_zero u.1)
  exact (congrArg (O.B (B.a B.v)) t.symm).trans
    (((inside O B.a_mem).1 _ _).trans (O.B.flip_zero u.2.2.1))

theorem visible : O.B (B.a B.v) R ≠ 0 := by
  have u := B.clear j₂ le_rfl
  rw [B.fst.perp u.2.2.1,O.B.add_left,O.B.flip_zero u.2.2.2,zero_add,O.B.scale_left,EF,if_pos rfl]
  exact mul_ne_zero ((map_ne_zero O.B.σ).mpr
    (mul_ne_zero ((map_ne_zero O.s.σ).mpr (eta_ne O)) B.paired)) (neg_ne_zero.mpr (eta_ne O))

theorem orth : O.B (B.a R) (B.a B.v) = 0 :=
  ((inside O B.a_mem).1 _ _).trans (B.clear j₂ le_rfl).2.2.2

theorem power [Fintype K] : B.matrix ^ (Fintype.card K ^ 2) = 1 :=
  B.slide.power ((singF C j₂).image (inside O B.a_mem)) B.orth

theorem fixed (y : V) (x : O.B L y = 0) (z : O.B R y = 0)
    (u : O.B y B.u = 0) (v : O.B y B.v = 0) : B.matrix y = y := by
  have e := B.fst.fixes x (O.B.flip_zero u)
  change B.a (B.r (B.a.symm y)) = y
  rw [B.a.symm_apply_eq.mpr e.symm,B.snd.fixes z (O.B.flip_zero v),e]

theorem before {i : Fin n} (h : i.val < k.val) :
    B.matrix (E C i) = E C i ∧ B.matrix (F C i) = F C i := by
  have d : j₂ ≠ i := fun e => h.ne (congrArg Fin.val e.symm)
  obtain ⟨a,b,c,t⟩ := B.clear i h.le
  exact ⟨B.fixed _ (EE _ _ _) (by rw [FE,if_neg d]) a c,
    B.fixed _ (by rw [EF,if_neg d]) (FF _ _ _) b t⟩

theorem reserved (A : Packet C (site m 2)) : Reserved C A.matrix := fun _ h => A.before h

end Packet

end QIso.Supplement.PolarPair
