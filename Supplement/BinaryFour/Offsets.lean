import Supplement.BinaryFour.Letters

/-!
# No translation permutes the six letters

A translation with nonzero projection onto the first plane sends
the second triple to a single point. If the projection vanishes it
fixes the first triple pointwise, so the translation is trivial.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.BinaryFour
open Module Submodule Polar Isometry FullDegree Recognition
open Equiv
universe v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {D : Model K V} {x y z : V}

variable (P : Pair O) (R : Pair P.residual)

theorem read_left {i j : Letters K} (h : P.read (point P R i) = P.read (point P R j))
    (k : P.read (point P R i) ≠ 0) : i = j := by
  rw [read] at k
  rw [read,read] at h
  split at k
  · rename_i t
    rw [if_pos t] at h
    split at h
    · rename_i u
      exact Prod.ext (t.trans u.symm) (Subtype.ext h)
    exact (k h).elim
  contradiction

theorem injective : Function.Injective (point P R) := by
  intro i j h
  have e := congrArg P.read h
  by_cases n : P.read (point P R i) = 0
  · have m := e.symm.trans n
    rw [read] at m n
    have t : i.1 = false := Bool.eq_false_iff.mpr (fun q => i.2.property (by rwa [if_pos q] at n))
    have w : j.1 = false := Bool.eq_false_iff.mpr (fun q => j.2.property (by rwa [if_pos q] at m))
    have p : R.put i.2.val = R.put j.2.val := Subtype.ext (by
      simpa only [point,t,w,Bool.false_eq_true,if_false] using h)
    refine Prod.ext (t.trans w.symm) (Subtype.ext ?_)
    exact (R.back _).symm.trans ((congrArg R.read p).trans (R.back _))
  exact read_left P R e n

theorem no_shift (f : Perm (Letters K)) {t : V}
    (h : ∀ i, point P R (f i) = point P R i + t) : f = 1 := by
  let a : Triple K := ⟨(1,0),by simp⟩
  let b : Triple K := ⟨(0,1),by simp⟩
  have w : P.read t = 0 := by
    by_contra n
    have m (x : Triple K) : P.read (point P R (f (false,x))) = P.read t := by
      rw [h,map_add,read P R (false,x)]
      simp
    have e := f.injective (read_left P R ((m a).trans (m b).symm) ((m a).trans_ne n))
    have p := congrArg (fun x : Letters K => x.2.val.1) e
    exact one_ne_zero (α := K) p
  have i : P.read (point P R (true,a)) ≠ 0 := by simpa only [read,if_true] using a.property
  have l : (true,a) = f (true,a) := read_left P R (by rw [h,map_add,w,add_zero]) i
  have k := h (true,a)
  rw [←l] at k
  have kt : t = 0 := add_eq_left.mp k.symm
  apply Perm.ext
  intro j
  apply injective P R
  simpa only [kt,add_zero] using h j

end QIso.Supplement.BinaryFour
