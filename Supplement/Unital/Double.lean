import Supplement.Outer.Derived
import Supplement.AutomorphismCounts
import Mathlib.GroupTheory.Sylow

/-!
# Automorphisms and an ordered pair of Sylow subgroups

If the first Sylow subgroup is transitive on the other points,
every outer class has a representative preserving the pair.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Supplement.Unital
open Subgroup MulAction Factors
universe u v w
variable {T : Type v} [Group T] {p : ℕ} {P Q : Sylow p T}

def both (P Q : Sylow p T) : Subgroup (MulAut T) :=
  stabilizer (MulAut T) P ⊓ stabilizer (MulAut T) Q

def diagonal (P Q : Sylow p T) : Subgroup T :=
  stabilizer T P ⊓ stabilizer T Q

def moves (P Q : Sylow p T) : Prop :=
  ∀ R : Sylow p T, R ≠ P → ∃ t ∈ P.toSubgroup, t • Q = R

theorem shuttle (a : MulAut T) (t : T) (R : Sylow p T) :
    a • (t • R) = a t • (a • R) := by
  rw [Sylow.smul_def,Sylow.smul_def,←mul_smul,←mul_smul]
  have h : a * MulAut.conj t = MulAut.conj (a t) * a := by
    apply MulEquiv.ext
    intro x
    change a (MulAut.conj t x) = MulAut.conj (a t) (a x)
    rw [MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]
  rw [h]

theorem preserves (a : both P Q) {t : T} (m : t ∈ diagonal P Q) :
    a.val t ∈ diagonal P Q := by
  have b (R : Sylow p T) (x : a.val • R = R) (y : t • R = R) : a.val t • R = R := by
    have d := shuttle a.val t R
    rw [y,x] at d
    exact d.symm
  exact ⟨b _ a.property.1 m.1,b _ a.property.2 m.2⟩

theorem image (a : both P Q) {t : T} (m : t ∈ P.toSubgroup) : a.val t ∈ P.toSubgroup := by
  have f : a.val • P = P := a.property.1
  have h := Subgroup.smul_mem_pointwise_smul t a.val P.toSubgroup m
  rwa [←Sylow.pointwise_smul_def,f,MulAut.smul_def] at h

variable [Finite T]

theorem size (t : moves P Q) : Nat.card (Sylow p T) ≤ 1 + Nat.card P.toSubgroup := by
  let f : Unit ⊕ P.toSubgroup → Sylow p T := Sum.elim (fun _ => P) (fun x => x.val • Q)
  have onto : Function.Surjective f := by
    intro R
    by_cases m : R = P
    · exact ⟨.inl (),m.symm⟩
    obtain ⟨a,h,u⟩ := t R m
    exact ⟨.inr ⟨a,h⟩,u⟩
  have k := Nat.card_le_card_of_surjective f onto
  rwa [Nat.card_sum,Nat.card_unique (α := Unit)] at k

theorem pair_bound (t : moves P Q) :
    Nat.card (MulAut T) ≤ (1 + Nat.card P.toSubgroup)^2 * Nat.card (both P Q) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (size t) 2))
  rw [sq,←Nat.card_prod]
  apply Index.label_count _ id Function.injective_id (fun a => (a • P,a • Q))
  intro a b h
  have c (R : Sylow p T) (w : a • R = b • R) : (b⁻¹*a) • R = R := by
    rw [mul_smul,w,inv_smul_smul]
  exact ⟨c _ (congrArg Prod.fst h),c _ (congrArg Prod.snd h)⟩

theorem to_outer [Fact p.Prime] (d : Q ≠ P) (t : moves P Q) [IsSolvable (both P Q)] :
    IsSolvable (Out T) := by
  let q := QuotientGroup.mk' (inners T)
  apply solvable_of_surjective (f := q.comp (both P Q).subtype)
  intro z
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (inners T) z
  obtain ⟨g,h⟩ := exists_smul_eq T (a • P) P
  let b := MulAut.conj g * a
  have f : b • P = P := by rw [show b = _ from rfl,mul_smul,←Sylow.smul_def,h]
  obtain ⟨u,m,v⟩ := t (b • Q) (fun k => d (smul_left_cancel b (k.trans f.symm)))
  have j : MulAut.conj u⁻¹ * b ∈ both P Q := by
    have r := Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer m)
    rw [both,Subgroup.mem_inf]
    constructor
    · rw [mem_stabilizer_iff,mul_smul,f,←Sylow.smul_def,inv_smul_eq_iff,r]
    rw [mem_stabilizer_iff,mul_smul,←Sylow.smul_def,inv_smul_eq_iff,v]
  have l (w : T) : q (MulAut.conj w) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨w,rfl⟩
  refine ⟨⟨_,j⟩,?_⟩
  change q (MulAut.conj u⁻¹ * (MulAut.conj g * a)) = q a
  rw [map_mul,map_mul,l,l,one_mul,one_mul]

theorem determined [IsSimpleGroup T] [Fact p.Prime] (d : Q ≠ P) (t : moves P Q)
    (a : both P Q) (fixed : ∀ x ∈ P.toSubgroup, a.val x = x) : a = 1 := by
  have y : a.val • Q = Q := a.property.2
  have b (R : Sylow p T) : a.val • R = R := by
    by_cases k : R = P
    · subst R
      exact a.property.1
    obtain ⟨g,m,rfl⟩ := t R k
    rw [shuttle,fixed g m,y]
  let f := MulAction.toPermHom T (Sylow p T)
  have i : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker inferInstance).resolve_right
    intro h
    obtain ⟨g,e⟩ := exists_smul_eq T P Q
    have z : f g = 1 := MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top g : g ∈ f.ker)
    exact d (e.symm.trans (DFunLike.congr_fun z P))
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  apply i
  apply Equiv.ext
  intro R
  change a.val x • R = x • R
  have k := shuttle a.val x R
  rw [b,b] at k
  exact k.symm

end QIso.Supplement.Unital
