import Supplement.TableWeight.InnerImage
import Supplement.JointWeight.Bounds
import Supplement.Threshold.Central
import Supplement.Normalizer.LargeSection
import Quasigroup.PrimeBridgePull
import Supplement.SimpleRestriction
import Quasigroup.OrbitCharge

/-!
# The nonabelian cost of a primitive group with a large section

Conjugate the quasisimple subgroup R and pass to its central
quotient T. Use a simple summand of the restriction to trade
the centralizer cost against the least index of T. For the
outer image only the nonabelian composition weight is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Diagonal Primitive Factors Overlap Subgroup Moving Equiv
universe u
variable {G P : Type u} [Group G] [Group P]

def quotientAction (G : Type u) [Group G] :
    MulAut G →* MulAut (G ⧸ center G) where
  toFun x := QIso.Supplement.centralQuotient x
  map_one' := by
    apply MulEquiv.ext
    intro t
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ t
    rfl
  map_mul' x y := by
    apply MulEquiv.ext
    intro t
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ t
    rfl

variable (R : Subgroup P) [R.Normal]

def onSimple : P →* MulAut (R ⧸ center R) :=
  (quotientAction R).comp MulAut.conjNormal

theorem contains_inner : ContainsInner (onSimple R).range := by
  intro a
  obtain ⟨r,rfl⟩ := QuotientGroup.mk'_surjective (center R) a
  refine ⟨r.val,?_⟩
  apply MulEquiv.ext
  intro t
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (center R) t
  rfl

theorem quotient_kernel (q : Quasi R) : (onSimple R).ker ≤ centralizer (R : Set P) := by
  intro g hg
  have h : quotientAction R (MulAut.conjNormal g) = quotientAction R 1 :=
    (MonoidHom.mem_ker.mp hg).trans (map_one (quotientAction R)).symm
  have c : (MulAut.conjNormal g : MulAut R) = 1 := Threshold.faithful q h
  refine mem_centralizer_iff.mpr fun x hx => ?_
  have e : g*x*g⁻¹ = x := congrArg Subtype.val (DFunLike.congr_fun c (⟨x,hx⟩ : R))
  exact (mul_inv_eq_iff_eq_mul.mp e).symm

/-- With the full outer order bound, the same argument also
prices the index. This stronger input is not needed for the
composition weights. -/
theorem index_square [Finite P] [Nontrivial (R ⧸ center R)] (q : Quasi R) {m : ℕ}
    (out : JointWeight.OuterOrder.{u})
    (joint : leastIndex (R ⧸ center R) ^ 2 * Nat.card (centralizer (R : Set P)) ≤ m^2) :
    R.index * leastIndex (R ⧸ center R) ≤ m^2 := by
  letI := q.simple
  let T := ↥R ⧸ center R
  have na : Nonabelian T := PrimeBridge.nonabelian q
  have o := out T na
  have inner : Nat.card (inners T) ≤ Nat.card R :=
    (Nat.card_le_card_of_surjective _
      (MulAut.conj : T →* MulAut T).rangeRestrict_surjective).trans
    (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (center R)))
  have order : Nat.card (MulAut T) ≤ leastIndex T * Nat.card R := by
    rw [←(inners T).index_mul_card,index_eq_card]
    exact Nat.mul_le_mul o inner
  have price : R.index ≤ leastIndex T * Nat.card (centralizer (R : Set P)) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := R))
    rw [index_mul_card]
    exact (Threshold.ambient R q).trans ((Nat.mul_le_mul order le_rfl).trans_eq (by ring))
  exact (Nat.mul_le_mul_right _ price).trans ((le_of_eq (by ring :
    leastIndex T * Nat.card (centralizer (R : Set P)) * leastIndex T =
    leastIndex T ^ 2 * Nat.card (centralizer (R : Set P)))).trans joint)

section
open Clifford Module
variable {V : Type u} [AddCommGroup V] [Finite V] {π : P →* AddAut V}

omit [R.Normal] in
/-- At multiplicity one the centralizer is a subgroup of the units
of the endomorphism field. In particular it adds no simple weight. -/
theorem simple_centralizer (mono : Function.Injective π)
    (s : IsSimpleModule (operatorRing (π.comp R.subtype)) V) :
    (∀ a b : centralizer (R : Set P), a*b = b*a) ∧
      ∀ x : V, x ≠ 0 → Function.Injective
        (fun a : centralizer (R : Set P) => π a.val x) := by
  let D := operatorRing (π.comp R.subtype)
  letI : IsSimpleModule D V := s
  letI : Field (End D V) := schurField D V
  have linear (a : centralizer (R : Set P)) :
      D ≤ Subring.centralizer ({(π a.val).toAddMonoidHom} : Set (AddMonoid.End V)) := by
    apply Subring.closure_le.mpr
    rintro _ ⟨x,rfl⟩
    apply Subring.mem_centralizer_iff.mpr
    rintro _ rfl
    have c := congrArg π (mem_centralizer_iff.mp a.property x.val x.property)
    rw [map_mul,map_mul] at c
    exact congrArg AddEquiv.toAddMonoidHom c.symm
  let L (a : centralizer (R : Set P)) : End D V :=
    { (π a.val).toAddMonoidHom with
      map_smul' := fun r x => DFunLike.congr_fun
        (Subring.mem_centralizer_iff.mp (linear a r.property) _ (Set.mem_singleton _)) x }
  constructor
  · intro x y
    apply Subtype.ext
    apply mono
    rw [Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul]
    exact AddEquiv.ext fun z => DFunLike.congr_fun (mul_comm (L x) (L y)) z
  intro x h a b e
  apply Subtype.ext
  apply mono
  apply AddEquiv.ext
  intro y
  obtain ⟨r,rfl⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.mp s).2 x h y
  change L a (r • x) = L b (r • x)
  rw [map_smul,map_smul,show L a x = L b x from e]

omit [R.Normal] in
/-- The central quotient is visible on the orbit of a block whenever
the block stabilizer contains the centralizer but misses some of R. -/
theorem block_degree [Finite P] [Nontrivial (R ⧸ center R)] (B : Subgroup P)
    (sub : centralizer (R : Set P) ≤ B) (miss : ¬ R ≤ B) :
    leastIndex (R ⧸ center R) ≤ B.index := by
  let f := QuotientGroup.mk' (center R)
  let D := B.subgroupOf R
  have l : f.ker ≤ D := by
    rw [show f.ker = center R from QuotientGroup.ker_mk' _]
    intro x h
    exact sub (mem_centralizer_iff.mpr fun y hy =>
      congrArg Subtype.val (mem_center_iff.mp h (⟨y,hy⟩ : R)))
  have ne : D.map f ≠ ⊤ := by
    intro z
    have e := comap_map_eq_self l
    rw [z,comap_top] at e
    exact miss (subgroupOf_eq_top.mp e.symm)
  have p := leastIndex_le ne
  rw [D.index_map_eq (QuotientGroup.mk'_surjective _) l] at p
  exact p.trans ((relIndex_le_of_le_right (le_top : R ≤ ⊤)
    (show B.relIndex ⊤ ≠ 0 by rw [relIndex_top_right]; exact index_ne_zero_of_finite)).trans_eq
      (relIndex_top_right B))

open Axes in
/-- An abelian centralizer acting freely off zero leaves at least
one orbit moved by R. The stabilizers of a vector and of its orbit
separate the two factors in the product. -/
theorem orbit_degree [Finite P] [Nontrivial (R ⧸ center R)] (q : Quasi R)
    (mono : Function.Injective π)
    (comm : ∀ a b : centralizer (R : Set P), a*b = b*a)
    (free : ∀ x : V, x ≠ 0 →
      Function.Injective (fun a : centralizer (R : Set P) => π a.val x)) :
    leastIndex (R ⧸ center R) * Nat.card (centralizer (R : Set P)) ≤ Nat.card V := by
  let C := centralizer (R : Set P)
  let ρ : P →* Perm V :=
    { toFun := fun g => (π g).toEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro g h; rw [map_mul]; rfl }
  let L := Cells.system ρ C
  have moved : ∃ x : V, ¬ R ≤ L.stabilizer (L.q x) := by
    by_contra! h
    have all (x : V) (g : R) : ∃ z ∈ C, ρ z x = ρ g.val x := by
      apply (Cells.same ρ C _ _).mp
      exact (L.equiv g.val x).trans (h x g.property) |>.symm
    obtain ⟨a,b,neq⟩ := PrimeBridge.nonabelian q
    obtain ⟨r,rfl⟩ := QuotientGroup.mk'_surjective (center R) a
    obtain ⟨s,rfl⟩ := QuotientGroup.mk'_surjective (center R) b
    apply neq
    rw [←map_mul,←map_mul]
    apply congrArg
    apply Subtype.ext
    apply mono
    apply AddEquiv.ext
    intro x
    obtain ⟨z,hz,ez⟩ := all x r
    obtain ⟨w,hw,ew⟩ := all x s
    have t : z*w = w*z := congrArg Subtype.val (comm ⟨z,hz⟩ ⟨w,hw⟩)
    change ρ (r.val*s.val) x = ρ (s.val*r.val) x
    rw [map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,← ew,← ez,← Perm.mul_apply,
      ← Perm.mul_apply,← map_mul,← map_mul,mem_centralizer_iff.mp hw _ r.property,
      mem_centralizer_iff.mp hz _ s.property,map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,
      ← ez,← ew,← Perm.mul_apply,← Perm.mul_apply,← map_mul,← map_mul,t]
  obtain ⟨x,hx⟩ := moved
  let B := L.stabilizer (L.q x)
  let F := fixed ρ x
  have u : F ≤ B := by
    intro g hg
    change L.act g (L.q x) = L.q x
    rw [←L.equiv,show ρ g x = x from hg]
  have n : x ≠ 0 := by
    intro e
    exact hx (fun g _ => u (show ρ g x = x from e.symm ▸ map_zero (π g)))
  have v : C ≤ B := (Cells.inside ρ C).trans (L.kernel_le _)
  have dis : C ⊓ F = ⊥ := by
    refine eq_bot_iff.mpr fun a ha => mem_bot.mpr ?_
    apply congrArg Subtype.val (free x n (a₁ := ⟨a,ha.1⟩) (a₂ := 1) ?_)
    exact (show π a x = x from ha.2).trans (by simp)
  have price := relIndex_le_of_le_right v (show F.relIndex B ≠ 0 from index_ne_zero_of_finite)
  rw [←inf_relIndex_left,dis,relIndex_bot_left] at price
  rw [mul_comm]
  exact (Nat.mul_le_mul price (block_degree R B v hx)).trans
    ((relIndex_mul_index u).le.trans (fixed_index ρ x))

/-- Two copies pay for two powers of the least index. With one
copy the scalar orbits pay for the centralizer and one power. -/
theorem copy_degree [Finite P] [Nontrivial V] [Nontrivial (R ⧸ center R)] (q : Quasi R) (mono : Function.Injective π)
    (irr : (motion π R).Irreducible) (prim : (motion π R).Primitive)
    (c : Nat.card (centralizer (R : Set P)) ≤ Nat.card V) :
    leastIndex (R ⧸ center R) ^ 2 * Nat.card (centralizer (R : Set P)) ≤ Nat.card V^2 := by
  letI := q.simple
  obtain ⟨S,h⟩ := IsAtomic.exists_atom (Submodule (operatorRing (π.comp R.subtype)) V)
  have s := isSimpleModule_iff_isAtom.mpr h
  let σ := Restrict.rep (π.comp R.subtype) S
  let b : R →* Perm S :=
    { toFun := fun g => (σ g).toEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro x y; rw [map_mul]; rfl }
  have inj : Function.Injective σ := Restrict.faithful π R irr prim mono S s
  have k : Function.Injective b :=
    fun x y a => inj (AddEquiv.ext fun v => DFunLike.congr_fun a v)
  have size := central_degree b k (PrimeBridge.nonabelian q)
  have bound := size.trans (Nat.card_le_card_of_injective _ S.subtype_injective)
  rcases Restrict.sizes π R irr prim S s with one|several
  · let e := LinearEquiv.ofBijective S.subtype
      ((Nat.bijective_iff_injective_and_card _).mpr ⟨S.subtype_injective,one⟩)
    obtain ⟨comm,free⟩ := simple_centralizer R mono (e.isSimpleModule_iff.mp s)
    rw [sq,sq,mul_assoc]
    exact Nat.mul_le_mul bound (orbit_degree R q mono comm free)
  rw [sq (Nat.card V)]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left size 2).trans several) c

end

/-- The outer image costs at most one minimum degree in logarithms.
The kernel and two of the remaining three degrees share the square
bound from the same subgroup. -/
theorem large_section_cost [Finite P] [Nontrivial (R ⧸ center R)] {m : ℕ}
    (out : JointWeight.OuterMass.{u}) (q : Quasi R)
    (joint : leastIndex (R ⧸ center R) ^ 2 * Nat.card (centralizer (R : Set P)) ≤ m ^ 2) :
    weight.total P ≤ 4 * lg m := by
  letI := q.simple
  let T := ↥R ⧸ center R
  have na : Nonabelian T := PrimeBridge.nonabelian q
  obtain ⟨A,e⟩ := inner_image weight na _ (contains_inner R)
  have a : weight.total A ≤ lg (leastIndex T) :=
    compare_mass.2.1.trans ((xi_subgroup A).trans (out T na))
  rw [weight.image (onSimple R),e,simple na]
  have v : value T ≤ 3 * lg (leastIndex T) := min_le_right _ _
  have kernel : weight.total (onSimple R).ker ≤ lg (Nat.card (centralizer (R : Set P))) :=
    mass_bits.trans (monotone Nat.card_pos (card_le_of_le (quotient_kernel R q)))
  have j := monotone (Nat.mul_pos (pow_pos (leastIndex_pos T) 2) Nat.card_pos) joint
  rw [lg_mul (pow_pos (leastIndex_pos T) 2) Nat.card_pos,lg_pow,lg_pow] at j
  rw [Nat.cast_ofNat] at j
  have c : 0 ≤ lg (Nat.card (centralizer (R : Set P))) := bits_nonneg _
  linarith only [v,a,kernel,j,c]

end QIso.Supplement.TableWeight
