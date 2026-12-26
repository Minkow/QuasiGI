import Supplement.PolarPair.Detection
import Supplement.PolarPair.Probe

/-!
# Extracting short roots and the residual space

One mixed shear reads a nonzero coordinate of the translated
endpoint. Applying the conjugated translation on the growth
subspace then recovers both original parameters.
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

theorem low_ne {j : Fin n} {k : Fin 3} (a : k.val < 2) (h : 2 ≤ j.val) : site m k ≠ j :=
  fun e => a.not_ge (h.trans_eq (congrArg Fin.val e).symm)

namespace Packet

variable {i : Fin n}

theorem at_point (B : Packet C i) (l : ContainsLinear C H) (h : B.matrix ∈ H)
    (lt : j.val < i.val) (e : ∀ k, E C k ∈ growth H (singE C j)) :
    ∀ w, O.B (E C j) w = 0 → w ∈ growth H (singE C j) := by
  let U := growth H (singE C j)
  have f (k : Fin n) (r : j ≠ k) : F C k ∈ U :=
    (l.positive r).grows _ (by rw [EF,if_neg r])
  apply perpendicular C j e f
  have p := f i (fun h => lt.ne (congrArg Fin.val h))
  obtain ⟨r,t⟩ := B.slide.read (e i) p B.unit B.cross B.visible
    (fun _ b => grow_move b h B.iso (B.before lt).1)
  have q := read_extra B.fst (e i) (by rw [EF,if_pos rfl]; exact neg_ne_zero.mpr (eta_ne O)) p r
  apply B.span U q
  rw [B.fst.perp (B.clear i le_rfl).2.2.1] at t
  exact (U.add_mem_iff_left (U.smul_mem _ (e i))).mp t

variable (B : Packet C (site m 2))
local notation "j₂" => site m 2
local notation "L" => E C j₂
local notation "R" => F C j₂

theorem fix_E {k : Fin 3} (h : k.val < 2) : B.matrix (E C (site m k)) = E C (site m k) :=
  (B.reserved _ h).1

theorem fix_F {k : Fin 3} (h : k.val < 2) : B.matrix (F C (site m k)) = F C (site m k) :=
  (B.reserved _ h).2

variable (l : ContainsLinear C H) (h : B.matrix ∈ H) (sub : H ≤ fullGroup O)
include B l h sub

theorem positive (ne : i ≠ j) : Roots H O (E C i) (E C j) := by
  obtain ⟨k,r,_,t⟩ := B.hit
  have s (a : Fin 3) (d : a.val < 2) : O.B (E C (site m a)) (B.matrix R) = 0 := by
    have e := B.iso.1 (E C (site m a)) R
    rwa [B.fix_E d,EF,if_neg (apart m (by intro h; subst a; exact (lt_irrefl 2) d))] at e
  have u := (l.positive (apart m (by decide : (0 : Fin 3) ≠ 2))).conj h B.iso
  rw [B.fix_E (by decide)] at u
  apply all_E l _ (first_edge m) ne
  exact u.probe (l.mixed (low_ne (m := m) (k := 1) (by decide) r)) (singE _ _) ((singF _ _).image B.iso)
    (s 0 (by decide)) (by rw [EF,if_neg (low_ne (m := m) (k := 0) (by decide) r)]) (EE _ _ _)
    (O.B.flip_zero (s 1 (by decide))) t sub

theorem negative (ne : i ≠ j) : Roots H O (F C i) (F C j) := by
  obtain ⟨k,r,t,_⟩ := B.hit
  have s (a : Fin 3) (d : a.val < 2) : O.B (F C (site m a)) (B.matrix L) = 0 := by
    have e := B.iso.1 (F C (site m a)) L
    rwa [B.fix_F d,FE,if_neg (apart m (by intro h; subst a; exact (lt_irrefl 2) d))] at e
  have u := (l.mixed (apart m (by decide : (2 : Fin 3) ≠ 0))).conj h B.iso
  rw [B.fix_F (by decide)] at u
  apply all_F l _ (first_edge m) ne
  exact u.probe (l.positive (low_ne (m := m) (k := 1) (by decide) r).symm) (singF _ _) ((singE _ _).image B.iso)
    (s 0 (by decide)) (by rw [FE,if_neg (low_ne (m := m) (k := 0) (by decide) r)]) (FF _ _ _)
    (O.B.flip_zero (s 1 (by decide))) t sub

end Packet

end QIso.Supplement.PolarPair
