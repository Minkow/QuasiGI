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
variable (B : Packet C m)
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

theorem grows : ∀ w, O.B (E C (site m 0)) w = 0 → w ∈ growth H (singE C (site m 0)) := by
  let U := growth H (singE C (site m 0))
  have e (j : Fin n) : E C j ∈ U := by
    by_cases eq : site m 0 = j
    · subst j
      exact own _ _
    exact (B.positive l h sub eq).grows _ (EE _ _ _)
  have f (j : Fin n) (r : site m 0 ≠ j) : F C j ∈ U :=
    (l.positive r).grows _ (by rw [EF,if_neg r])
  apply perpendicular C (site m 0) e f
  have p := f j₂ (apart m (by decide))
  obtain ⟨r,t⟩ := B.slide.read (e j₂) p B.unit B.cross B.visible
    (fun _ b => grow_move b h B.iso (B.fix_E (by decide)))
  have q := read_extra B.fst (e j₂) (by rw [EF,if_pos rfl]; exact neg_ne_zero.mpr (eta_ne O)) p r
  apply B.span U q
  rw [B.fst.perp (B.clear j₂ (by change 2 < 3; decide)).2.2.1] at t
  exact (U.add_mem_iff_left (U.smul_mem _ (e j₂))).mp t

end Packet

end QIso.Supplement.PolarPair
